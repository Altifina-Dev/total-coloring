import MultiMain.RestoreData
import MultiMain.StageNames
import MultiTotalNext.RoundStagePlan

/-! Initial conditions for the stages. Distinguish original names
from the first parity joins and all subsequent joins. -/

namespace MultiTotal.Stage

open Finset Factor TotalColoring.Reserve TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I B : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {C D : Finset E} {d N j l t r k h p a s : ℕ} {θ γ β : ℝ}

structure State (G : Graph V E) (D : Finset E) (d N j l t r : ℕ) (θ γ β : ℝ) : Prop where
  budget : l*2^j + r ≤ d
  width : r ≤ t
  stop : γ*d/2 ≤ ((t-r : ℕ) : ℝ)
  td : t ≤ d
  even : Even t
  reg : ∀ x, (G.star univ x).card = t
  mu : G.mu ≤ 2
  gap : Gap G univ t (N*d) (margin d N β γ l)
  used : ∀ x, ((G.star (univ \ D) x).card:ℝ) ≤ changes d l θ γ

theorem State.choose [DecidableEq V] (st : State G D d N j l t r θ γ β)
    (plan : Plan d j N p β γ) {T : Finset (Finset V)} (cap : s ≤ 2^j)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d^p)
    (small : ∀ S ∈ T, S.card ≤ 1001*(N*d)) :
    ∃ M : Fin s → Finset E, Picked G univ T d N j t s γ M :=
  plan.choose ((Nat.le_add_right _ _).trans st.budget)
    (st.stop.trans (Nat.cast_le.mpr (Nat.sub_le _ _))) st.td st.even cap
    st.mu st.reg st.gap few small

abbrev InitialEdge (C : Finset E) (q : V → ℕ) (d : ℕ) [NeZero d] :=
  (Copies d × ↥C) ⊕ (Graph.joins (d := d) q).edgeSet

def initial (C D : Finset E) (q : V → ℕ) (d : ℕ) [NeZero d] : Finset (InitialEdge C q d) :=
  univ.filter fun e => match e with
    | .inl (_,z) => z.val ∈ D
    | _ => False

omit [Fintype E] in
theorem initial_card (G : Graph V E) (C D : Finset E)
    (q : V → ℕ) (d : ℕ) [NeZero d] (i : Copies d) (x : V) :
    (((G.spanning C).restored (d := d) q).star (initial C D q d) (i,x)).card =
      (G.star (C ∩ D) x).card := by
  symm
  let f (z : E) (hz : z ∈ G.star (C ∩ D) x) : InitialEdge C q d :=
    .inl (i, ⟨z, (mem_inter.mp (G.mem_star.mp hz).1).1⟩)
  apply card_bij f
  · intro z hz
    obtain ⟨he,ha⟩ := G.mem_star.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he).2⟩, ?_⟩
    change (i,G.a z) = (i,x) ∨ (i,G.b z) = (i,x)
    simpa only [Graph.Inc, Prod.mk.injEq, true_and] using ha
  · intro z hz w hw h
    exact congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj h)).2
  · rintro (⟨j,z⟩ | e) he
    · obtain ⟨ho,ha⟩ := mem_filter.mp he
      have hd : z.val ∈ D := (mem_filter.mp ho).2
      change (j,G.a z.val) = (i,x) ∨ (j,G.b z.val) = (i,x) at ha
      simp only [Prod.mk.injEq] at ha
      have hi : j = i := by tauto
      subst j
      exact ⟨z.val, G.mem_star.mpr ⟨mem_inter.mpr ⟨z.property, hd⟩, by unfold Graph.Inc; tauto⟩, rfl⟩
    · exact False.elim (mem_filter.mp (mem_filter.mp he).1).2

open Protect

variable [NeZero d] {W R F : Finset E} {H L : Finset V} {S : I → Finset V}
    {f : V → ℕ} {A : ↥H → Finset E} {layout : PadLayout G B} {η : ℝ}

theorem launch (plan : Plan d j N p β (4*share a))
    (deg : Degrees d a k h)
    (late : 4*share a*d ≤ s) (split : r + s = d + 2)
    (m : Restoration layout W R F H L S f d N h (θ*(4*share a)) η β A)
    (original : ∀ x, (G.star (univ \ D) x).card ≤ 1) :
    State m.host (initial (surviving W F A m.removed) D m.q d)
      d N j 0 h r θ (4*share a) β := by
  have inv : 8 / (4*share a) = 2 * ((2^a:ℕ):ℝ) := by
    unfold share
    push_cast
    field_simp
    ring
  have cnt : (r:ℝ) + s = d + 2 := by exact_mod_cast split
  have enough : 4*share a*d/2 ≤ (h:ℝ) - r := by
    have slack := plan.room
    rw [inv] at slack
    linarith only [slack,cnt,deg.restLow,late]
  have ok : r ≤ h := Nat.cast_le (α := ℝ) |>.mp
    (sub_nonneg.mp ((by unfold share; positivity : 0 ≤ 4*share a*d/2).trans enough))
  refine ⟨by simpa using ok.trans deg.hd,ok,by rw [Nat.cast_sub ok]; exact enough,
    deg.hd,deg.he,m.reg,m.mu,?_,?_⟩
  · intro U hu
    rw [margin,Nat.cast_zero,zero_mul,sub_zero,count,inter_univ]
    exact m.gap U hu
  · rintro ⟨i,x⟩
    let C := surviving W F A m.removed
    have diff : G.star (C \ D) x ⊆ G.star (univ \ D) x :=
      filter_subset_filter _ (fun e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩)
    have one := (card_le_card diff).trans (original x)
    have before := retained G C D x
    have after := retained m.host univ (initial C D m.q d) (i,x)
    rw [univ_inter,initial_card,← Graph.deg,m.reg] at after
    have eq : (G.star C x).card + m.q x = h := m.pruned.reg x
    change (m.host.star (univ \ initial C D m.q d) (i,x)).card + (G.star (C ∩ D) x).card = h at after
    have extra : (m.host.star (univ \ initial C D m.q d) (i,x)).card ≤ 1 + m.q x := by omega
    have sub : m.q x ≤ Protect.edits G W C m.q x := Nat.le_add_left _ _
    have bound := (Nat.cast_le (α := ℝ) |>.mpr sub).trans (m.edits x)
    apply (Nat.cast_le.mpr extra).trans
    unfold changes
    push_cast
    rw [← mul_div_assoc] at bound
    linarith only [bound]

end
end MultiTotal.Stage
