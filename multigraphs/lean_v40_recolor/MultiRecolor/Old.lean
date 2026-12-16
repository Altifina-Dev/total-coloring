import MultiRecolor.Names
import TotalColoring.FlowOld

/-! The matching steps of a selected path remain unchanged after
transfer. At a live vertex the step must have a physical name. In
a paired core a shortcut can instead join two free vertices, whose
contributions to the old discrepancy cancel. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {S : Finset V} {T τ : ℝ} {X : System C S m T τ}
    {K : Trial V C m → Prop} {H : TotalColoring.Oriented.System.Transfers V C}

theorem mem_packSites {c : C} {v : V} : v ∈ packSites K c ↔ changed K c v := by
  rw [packSites, mem_filter, and_iff_right (mem_univ _)]

variable [Fintype C] [DecidableEq C]

theorem packSites_sum (pack : X.Pack H K) (c : C) (f : V → ℝ) :
    ∑ v ∈ packSites K c, f v =
      ∑ p ∈ univ.filter (fun p => K p ∧ p.1 = c), ∑ v ∈ visits p, f v := by
  let L := univ.filter (fun p => K p ∧ p.1 = c)
  have eq : packSites K c = L.biUnion visits := by
    ext v
    rw [mem_packSites, mem_biUnion]
    simp only [L, mem_filter, mem_univ, true_and, and_assoc, changed]
  have dis : (L : Set (Trial V C m)).PairwiseDisjoint visits := by
    intro p hp q hq ne
    obtain ⟨kp, cp⟩ := (mem_filter.mp hp).2
    obtain ⟨kq, cq⟩ := (mem_filter.mp hq).2
    exact disjoint_left.mpr fun _ xp xq => ne (pack.same kp kq (cp.trans cq.symm) xp xq)
  rw [eq]
  exact sum_biUnion dis

variable [Fintype I] [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U Y : C → Finset E} {A B : I → Finset V} {n d : ℕ} {u z γ κ g : ℝ}
    {x : TotalColoring.Flow.Index (misses G U S) → TotalColoring.Flow.Pick V n}
    (spec : PathEstimates G U R F A B S u z γ d X)
    (swaps : Swaps G R F U S A B u x Y d κ g)
    (pack : X.Pack H K) (usedEq : H.used = TotalColoring.Flow.used x)

include spec swaps pack usedEq

private theorem PathEstimates.pack_step {p : Trial V C m} (hp : K p) {v w : V}
    (hv : v ∈ visits p) (hw : w ∈ visits p) (pos : 0 < X.M p.1 v w) :
    (∃ e, e ∈ G.star (Y p.1) v ∧ e ∈ G.star (Y p.1) w ∧ v ≠ w) ∨
    (G.star (Y p.1) v = ∅ ∧ G.star (Y p.1) w = ∅ ∧
      ∃ i, (v ∈ A i ∧ w ∈ B i) ∨ (v ∈ B i ∧ w ∈ A i)) := by
  have off (a : V) (ha : a ∈ visits p) : a ∉ TotalColoring.Flow.used x p.1 := by
    rw [← usedEq]
    exact pack.untouched hp ha
  rw [swaps.outside _ v (off v hv), swaps.outside _ w (off w hw)]
  rcases spec.names.match_name _ (spec.matchings p.1) _ _ pos with
    ⟨e,⟨he,hb⟩,_⟩ | cross
  · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at hb
    obtain ⟨ne,ev,ew⟩ := hb
    exact .inl ⟨e,G.mem_star.mpr ⟨he,ev⟩,G.mem_star.mpr ⟨he,ew⟩,ne⟩
  exact .inr cross

private theorem PathEstimates.pack_partner {p : Trial V C m} (hp : K p)
    {v : V} (hv : v ∈ visits p) :
    (∃ e ∈ G.star (Y p.1) v, G.a e ∈ visits p ∧ G.b e ∈ visits p) ∨
    (G.star (Y p.1) v = ∅ ∧ ∃ i, v ∈ A i ∪ B i) := by
  obtain ⟨w,hw,step⟩ := X.paired_visit (pack.allowed p hp).2 hv
  have pos : 0 < X.M p.1 v w :=
    step.elim id fun h => h.trans_eq ((X.kernels p.1).matching.flip w v)
  rcases spec.pack_step swaps pack usedEq hp hv hw pos with
    ⟨e,ev,ew,ne⟩ | ⟨empty,_,i,cross⟩
  · have a := (G.mem_star.mp ev).2
    have b := (G.mem_star.mp ew).2
    have pair : (G.a e = v ∧ G.b e = w) ∨ (G.a e = w ∧ G.b e = v) := by
      unfold Graph.Inc at a b
      grind
    refine .inl ⟨e,ev,?_⟩
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hv,hw⟩
    · exact ⟨hw,hv⟩
  exact .inr ⟨empty,i,mem_union.mpr (cross.imp And.left And.left)⟩

theorem PathEstimates.pack_closed (c : C) (a : E) (ha : a ∈ Y c) :
    G.a a ∈ packSites K c ↔ G.b a ∈ packSites K c := by
  have both (v : V) (inc : G.Inc v a) (hit : v ∈ packSites K c) :
      G.a a ∈ packSites K c ∧ G.b a ∈ packSites K c := by
    obtain ⟨p,hp,rfl,hv⟩ := mem_packSites.mp hit
    rcases spec.pack_partner swaps pack usedEq hp hv with ⟨e,he,ea,eb⟩ | ⟨empty,_⟩
    · have eq := card_le_one.mp (swaps.matchings p.1 v) _ (G.mem_star.mpr ⟨ha,inc⟩) _ he
      subst e
      exact ⟨mem_packSites.mpr ⟨p,hp,rfl,ea⟩,mem_packSites.mpr ⟨p,hp,rfl,eb⟩⟩
    exact (not_nonempty_iff_eq_empty.mpr empty ⟨a,G.mem_star.mpr ⟨ha,inc⟩⟩).elim
  exact ⟨fun h => (both _ (.inl rfl) h).2,fun h => (both _ (.inr rfl) h).1⟩

theorem PathEstimates.pack_occupied (zones : Zones A B S) (c : C) (v : V)
    (hv : v ∈ packSites K c) (live : v ∈ S) : (G.star (Y c) v).Nonempty := by
  obtain ⟨p,hp,rfl,hit⟩ := mem_packSites.mp hv
  rcases spec.pack_partner swaps pack usedEq hp hit with ⟨e,he,_⟩ | ⟨_,i,out⟩
  · exact ⟨e,he⟩
  exact (zones.out v live i out).elim

theorem PathEstimates.pack_old_path (zones : Zones A B S) (k : I)
    (p : Trial V C m) (hp : K p) :
    (∑ v ∈ visits p, if ¬(G.star (Y p.1) v).Nonempty then sign (A k) (B k) v else 0) = 0 := by
  have valid := X.valid p (pack.allowed p hp).2
  refine TotalColoring.Flow.transfer_paired_sum valid.2.1 valid.2.2 _ ?_
  intro v hv w hw step
  rcases spec.pack_step swaps pack usedEq hp (List.mem_toFinset.mpr hv)
    (List.mem_toFinset.mpr hw) step with ⟨e,ev,ew,_⟩ | ⟨fv,fw,i,cross⟩
  · have mv : (G.star (Y p.1) v).Nonempty := ⟨e,ev⟩
    have mw : (G.star (Y p.1) w).Nonempty := ⟨e,ew⟩
    simp [mv,mw]
  rw [ite_eq_left (not_nonempty_iff_eq_empty.mpr fv),
    ite_eq_left (not_nonempty_iff_eq_empty.mpr fw)]
  exact zones.sign_cancel cross k

theorem PathEstimates.pack_old_sum (zones : Zones A B S) (k : I) (c : C) :
    (∑ v ∈ packSites K c, if ¬(G.star (Y c) v).Nonempty then sign (A k) (B k) v else 0) = 0 := by
  rw [packSites_sum pack]
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨kp,cp⟩ := (mem_filter.mp hp).2
  rw [← cp]
  exact spec.pack_old_path swaps pack usedEq zones k p kp

end
end MultiTotal.Walk
