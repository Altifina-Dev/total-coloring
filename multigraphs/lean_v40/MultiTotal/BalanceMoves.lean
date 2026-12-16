import MultiTotal.BalanceChains

/-!
# Balancing two families of coverage counts

First balance each part. Then balance the unions of paired parts, counting
uncovered vertices on the second side. The outer pairing extends the inner
pairing, so this second minimization preserves the first set of bounds.
-/

namespace MultiTotal.Graph.Painting

open Finset TotalColoring.Kempe
open scoped Classical
open private switched_gap from TotalColoring.BalancePart
noncomputable section

variable {V E C : Type} {G : Graph V E} (A : G.Painting C)
    {fine coarse : Finset (Finset V)} {flip : V → Prop}

def level (flip : V → Prop) (S : Finset V) (i : C) :=
  (S.filter (signed flip (A.hit i))).card

def Plain (fine : Finset (Finset V)) : Prop :=
  ∀ S ∈ fine, ∀ i j, A.coverage S i ≤ A.coverage S j + 2

def Evenly (fine coarse : Finset (Finset V)) (flip : V → Prop) : Prop :=
  A.Plain fine ∧ ∀ S ∈ coarse, ∀ i j, A.level flip S i ≤ A.level flip S j + 2

variable (grp : Grouping fine coarse flip)

include grp in
private theorem retain (B : G.Painting C) {a b : C}
    (D : Double fine coarse flip (A.hit a) (A.hit b))
    (t : V → Prop) (same : ∀ {x y}, D.outer.R x y → (t x ↔ t y))
    (left : B.hit a = exchange (A.hit a) (A.hit b) t)
    (right : B.hit b = exchange (A.hit b) (A.hit a) t)
    (other : ∀ i, i ≠ a → i ≠ b → B.hit i = A.hit i) :
    (A.Plain fine → B.Plain fine) ∧
      (A.Evenly fine coarse flip → B.Evenly fine coarse flip) := by
  have plain (old : A.Plain fine) : B.Plain fine := by
    intro S hs
    apply switched_gap (a := a) (b := b) (old S hs)
    · have h := D.inner.counts grp.parts hs t (fun link => same (D.extends_inner link))
      simp only [coverage, left, right]
      exact ⟨h.left, h.right⟩
    · intro i ha hb
      rw [coverage, coverage, other i ha hb]
  refine ⟨plain, fun old => ⟨plain old.1, ?_⟩⟩
  intro S hs
  apply switched_gap (a := a) (b := b) (old.2 S hs)
  · have h := D.outer.counts grp.cores hs t same
    simp only [level, left, right, signed_exchange]
    exact ⟨h.left, h.right⟩
  · intro i ha hb
    rw [level, level, other i ha hb]

variable [Fintype V]

include grp in
private theorem improve (old : A.Plain fine) {S : Finset V} (hs : S ∈ coarse)
    (a b : C) (less : A.level flip S b < A.level flip S a) :
    ∃ B : G.Painting C, B.Plain fine ∧
      Adjustment (fun M : G.Painting C => fun i : ↥coarse => M.level flip i.val) A B a b ∧
      B.level flip S a < A.level flip S a := by
  obtain ⟨D⟩ := double_pair grp (A.hit a) (A.hit b)
  obtain ⟨x, hx, ax, bx, no⟩ := D.outer.exists_unmatched grp.cores hs less
  let J := A.joined a b D.outer
  let k := J.connectedComponentMk x
  let t (y : V) := J.connectedComponentMk y = k
  have same {u v : V} (h : J.Adj u v) : t u ↔ t v := by
    unfold t
    rw [SimpleGraph.ConnectedComponent.sound h.reachable]
  have paired {u v : V} (h : D.outer.R u v) : t u ↔ t v := same (Or.inr (Or.inr h))
  obtain ⟨B, _, left, right, other⟩ :=
    A.switch a b t (fun h => same (h.imp_right Or.inl))
  have counts (i : ↥coarse) := D.outer.counts grp.cores i.property t paired
  have two (i : ↥coarse) : (D.outer.loose t i.val).card ≤ 2 :=
    A.loose_le a b D.outer k i.val
  refine ⟨B, (A.retain grp B D t paired left right other).1 old, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i c ca cb
    simp only [level, other c ca cb]
  · intro i
    simp only [level, left, right, signed_exchange]
    exact (counts i).total
  · intro i
    simp only [level, left, signed_exchange]
    exact (counts i).left
  · intro i
    simp only [level, left, signed_exchange]
    exact ⟨(counts i).loss.trans (Nat.add_le_add_left (two i) _),
      (counts i).gain.trans (Nat.add_le_add_left (two i) _)⟩
  · rw [level, left, signed_exchange]
    exact D.outer.decreases grp.cores hs t paired hx ax bx no rfl

include grp in
private theorem minimize [Fintype C] (old : A.Plain fine) :
    ∃ B : G.Painting C, B.Evenly fine coarse flip := by
  let Ω := {B : G.Painting C // B.Plain fine}
  let _ : Nonempty Ω := ⟨⟨A, old⟩⟩
  let h (z : Ω) (i : ↥coarse) := z.val.level flip i.val
  have move (z : Ω) (i : ↥coarse) (a b : C) (gap : h z i b + 3 ≤ h z i a) :
      ∃ z', Adjustment h z z' a b ∧ h z' i a < h z i a := by
    have less : h z i b < h z i a := by omega
    obtain ⟨B, good, adj, dec⟩ := z.val.improve grp z.property i.property a b less
    exact ⟨⟨B, good⟩, ⟨adj.fixed, adj.total, adj.between, adj.change⟩, dec⟩
  obtain ⟨z, ok⟩ := balance h move
  exact ⟨z.val, z.property, fun S hs => ok ⟨S, hs⟩⟩

include A grp in
theorem evenly [Fintype C] : ∃ B : G.Painting C, B.Evenly fine coarse flip := by
  have empty : Grouping ∅ fine (fun _ => False) :=
    ⟨by simp, grp.parts, by simp, by simp⟩
  obtain ⟨B, _, balanced⟩ := A.minimize empty (by simp [Plain])
  apply B.minimize grp
  intro S hs i j
  have eq (k : C) : B.level (fun _ => False) S k = B.coverage S k := by
    unfold level coverage
    congr 1
    exact filter_congr fun _ _ => by simp [signed]
  simpa only [eq] using balanced S hs i j

include grp in
/-- The groups are the components after joining paired ends. An arbitrary
set of components may be switched. The same hypotheses hold for the new
painting, so this construction can be applied again. -/
theorem regroup (old : A.Evenly fine coarse flip) (a b : C) :
    ∃ D : Double fine coarse flip (A.hit a) (A.hit b),
      (∀ k, (univ.filter fun x => (A.joined a b D.outer).connectedComponentMk x = k ∧
        (A.hit a x ↔ ¬A.hit b x) ∧ ¬∃ S ∈ coarse, x ∈ S).card ≤ 2) ∧
      ∀ choose : (A.joined a b D.outer).ConnectedComponent → Prop,
        ∃ B : G.Painting C, B.Evenly fine coarse flip ∧
          ∀ e, B.color e = nodePerm a b
            (fun v => choose ((A.joined a b D.outer).connectedComponentMk v)) (G.a e) (A.color e) := by
  obtain ⟨D⟩ := double_pair grp (A.hit a) (A.hit b)
  refine ⟨D, ?_, ?_⟩
  · intro k
    apply le_trans _ (A.ends a b D.outer k)
    apply card_le_card
    intro x hx
    obtain ⟨hu, eq, p, outside⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hu, eq, p, ?_⟩
    rintro ⟨y, h⟩
    obtain ⟨S, hs, hS, _⟩ := D.outer.inside h
    exact outside ⟨S, hs, hS⟩
  · intro choose
    let J := A.joined a b D.outer
    let t (v : V) := choose (J.connectedComponentMk v)
    have same {x y : V} (h : J.Adj x y) : t x ↔ t y := by
      unfold t
      rw [SimpleGraph.ConnectedComponent.sound h.reachable]
    have paired {x y : V} (h : D.outer.R x y) : t x ↔ t y := same (Or.inr (Or.inr h))
    obtain ⟨B, eq, left, right, other⟩ :=
      A.switch a b t (fun h => same (h.imp_right Or.inl))
    exact ⟨B, (A.retain grp B D t paired left right other).2 old, eq⟩

end
end MultiTotal.Graph.Painting
