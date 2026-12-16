import MultiTotalNext.PadShore
import MultiTotalNext.RoundSpanning

/-! The auxiliary matching has one end on each of two opposite
blocks, or both ends on a self-opposite block. Its names retain this
identity through any restriction and overlay. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V) {N d : ℕ}

def portMap (N d : ℕ) (i : I) : G.PadPort P d i ↪ G.PadVertex P N d where
  toFun p := .inr (.inl ⟨i,p⟩)
  inj' := by
    intro x y h
    simpa using h

def ports (N d : ℕ) (i : I) := univ.map (portMap G P N d i)

theorem sum_ports (N d : ℕ) (i : I) (w : G.PadVertex P N d → ℕ) :
    (∑ x ∈ ports G P N d i, w x) = ∑ p : G.PadPort P d i, w (.inr (.inl ⟨i,p⟩)) := by
  rw [ports,sum_map]
  rfl

theorem mem_ports (N d : ℕ) (i : I) (p : G.PadEnd P d) :
    Sum.inr (Sum.inl p) ∈ ports G P N d i ↔ p.1 = i := by
  rcases p with ⟨j,p⟩
  constructor
  · intro h
    obtain ⟨x,_,eq⟩ := mem_map.mp h
    exact (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj eq))).symm
  · intro h
    change j = i at h
    subst j
    exact mem_map.mpr ⟨p,mem_univ _,rfl⟩

private theorem port_inc (e : (G.nonvirtual P N d).EdgeType) (i : I) :
    (G.nonvirtual P N d).a e ∈ ports G P N d i ↔
      (G.nonvirtual P N d).b e ∈ ports G P N d (P.opposite i) := by
  rcases e with e | e
  · change Sum.inl (G.a e.val) ∈ ports G P N d i ↔
      Sum.inl (G.b e.val) ∈ ports G P N d (P.opposite i)
    simp [ports,portMap]
  · let K := portGraph V (G.PadExtra P N d) (G.padPeer P (d := d))
      (G.padPeer_involutive P) (G.padPeer_ne P)
    change (simpleNames K).a e ∈ ports G P N d i ↔
      (simpleNames K).b e ∈ ports G P N d (P.opposite i)
    have adj := simpleNames_adj K e
    generalize (simpleNames K).a e = x at adj ⊢
    generalize (simpleNames K).b e = y at adj ⊢
    rcases x with v | p | z <;> rcases y with w | q | b <;> try exact False.elim adj
    change G.padPeer P p = q at adj
    rw [← adj,mem_ports,mem_ports]
    change p.1 = i ↔ P.opposite p.1 = P.opposite i
    refine ⟨congrArg P.opposite,fun eq => ?_⟩
    exact (P.inv p.1).symm.trans ((congrArg P.opposite eq).trans (P.inv i))

theorem port_tally (Q : G.PadGraphs P N d) (J : SimpleGraph (G.PadVertex P N d))
    (C : Finset (G.padHost P Q).EdgeType) (M : Finset (↥C ⊕ J.edgeSet))
    (old : ∀ e ∈ M, ∃ t : ↥C, e = Sum.inl t ∧ t.val.isLeft) (i : I) :
    let H := ((G.padHost P Q).spanning C).overlay (simpleNames J)
    (∑ x ∈ ports G P N d i, (H.star M x).card) =
      ∑ x ∈ ports G P N d (P.opposite i), (H.star M x).card := by
  let H := ((G.padHost P Q).spanning C).overlay (simpleNames J)
  have key (e) (he : e ∈ M) (j : I) :
      H.a e ∈ ports G P N d j ↔ H.b e ∈ ports G P N d (P.opposite j) := by
    obtain ⟨⟨t,ht⟩,rfl,hl⟩ := old e he
    rcases t with x | y
    · exact port_inc G P x j
    · cases hl
  change (∑ x ∈ ports G P N d i, (H.star M x).card) =
    ∑ x ∈ ports G P N d (P.opposite i), (H.star M x).card
  rw [H.sum_inc,H.sum_inc]
  refine sum_congr rfl fun e he => ?_
  have rev := key e he (P.opposite i)
  rw [P.inv i] at rev
  by_cases hx : H.b e ∈ ports G P N d i <;>
    by_cases hy : H.b e ∈ ports G P N d (P.opposite i) <;>
      simp [key e he i,rev,hx,hy]

private theorem disjoint_old {W A B R K : Type} [Fintype A] [Fintype K]
    (X : Graph W A) (Y : Graph W B) (J : Graph W R)
    (C : Finset (A ⊕ B)) (M : K → Finset (↥C ⊕ R))
    (dis : Pairwise fun i j => Disjoint (M i) (M j))
    (old : ∀ j, ∀ e ∈ M j, ∃ t : ↥C, e = Sum.inl t ∧ t.val.isLeft)
    (x : W) (one : X.deg x = 1) :
    ∑ j, ((((X.overlay Y).spanning C).overlay J).star (M j) x).card ≤ 1 := by
  let H := ((X.overlay Y).spanning C).overlay J
  let S := fun j => H.star (M j) x
  have pair : (↑(univ : Finset K) : Set K).PairwiseDisjoint S :=
    fun i _ j _ h => (dis h).mono (filter_subset _ _) (filter_subset _ _)
  change (∑ j, (S j).card) ≤ 1
  rw [← card_biUnion pair]
  have hit (e) (he : e ∈ univ.biUnion S) :
      ∃ (t : ↥C) (a : A), e = Sum.inl t ∧ t.val = Sum.inl a ∧ a ∈ X.star univ x := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    obtain ⟨hm,inc⟩ := H.mem_star.mp hj
    obtain ⟨⟨t,ht⟩,rfl,hl⟩ := old j e hm
    rcases t with a | b
    · exact ⟨_,a,rfl,rfl,X.mem_star.mpr ⟨mem_univ _,inc⟩⟩
    · cases hl
  refine card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨t,a,rfl,ha,ia⟩ := hit e he
  obtain ⟨u,b,rfl,hb,ib⟩ := hit f hf
  have same := card_le_one.mp (show (X.star univ x).card ≤ 1 from one.le) a ia b ib
  apply congrArg Sum.inl
  apply Subtype.ext
  rw [ha,hb,same]

theorem port_total [Fintype V] [Fintype I] {K : Type} [Fintype K]
    (Q : G.PadGraphs P N d) (J : SimpleGraph (G.PadVertex P N d))
    (C : Finset (G.padHost P Q).EdgeType) (M : K → Finset (↥C ⊕ J.edgeSet))
    (dis : Pairwise fun i j => Disjoint (M i) (M j))
    (old : ∀ j, ∀ e ∈ M j, ∃ t : ↥C, e = Sum.inl t ∧ t.val.isLeft)
    (dp : 0 < d) (i : I) :
    let H := ((G.padHost P Q).spanning C).overlay (simpleNames J)
    (∑ j, ∑ x ∈ ports G P N d i, (H.star (M j) x).card) ≤ 2*d := by
  let H := ((G.padHost P Q).spanning C).overlay (simpleNames J)
  have cap (p : G.PadPort P d i) :
      ∑ j, (H.star (M j) (.inr (.inl ⟨i,p⟩))).card ≤ 1 :=
    disjoint_old (G.nonvirtual P N d)
      (simpleNames (TotalColoring.Host.join (G.padEmbed P N d) Q)) (simpleNames J) C M dis old _
      (G.nonvirtual_long P i (.inr (.inl p)))
  change (∑ j, ∑ x ∈ ports G P N d i, (H.star (M j) x).card) ≤ 2*d
  rw [sum_comm,sum_ports]
  exact (sum_le_sum (fun p _ => cap p)).trans (by simpa using (G.ports_few P dp i).le)

end
end MultiTotal.Stage
