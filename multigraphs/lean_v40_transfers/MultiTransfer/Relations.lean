import TotalColoring.SelectionLocalBranches

/-! Section 2's incidence convention, with explicit numerical bounds.
Multiplication under composition gives a bound for any fixed number
of steps, including steps taken in the reverse direction. -/

namespace MultiTotal.Holder

open Finset
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {a b : ℕ} {R : X → Y → Prop} {S : Y → Z → Prop}

def fibers (R : X → Y → Prop) (x : X) := univ.filter (R x)

omit [Fintype X] in
@[simp] theorem mem_fibers {x : X} {y : Y} : y ∈ fibers R x ↔ R x y :=
  mem_filter.trans (and_iff_right (mem_univ _))

structure Incidence (R : X → Y → Prop) (k : ℕ) : Prop where
  row : ∀ x, (fibers R x).card ≤ k
  col : ∀ y, (fibers (flip R) y).card ≤ k

def join (R : X → Y → Prop) (S : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, R x y ∧ S y z

theorem Incidence.rev (h : Incidence R a) : Incidence (flip R) a :=
  ⟨h.col,h.row⟩

theorem Incidence.sub {T : X → Y → Prop} (h : Incidence R a)
    (e : ∀ x y, T x y → R x y) : Incidence T a := by
  constructor
  · exact fun x => (card_le_card fun _ hy => mem_fibers.mpr (e x _ (mem_fibers.mp hy))).trans
      (h.row x)
  exact fun y => (card_le_card fun _ hx => mem_fibers.mpr (e _ y (by have q := mem_fibers.mp hx; exact q))).trans
    (h.col y)

private theorem fiber_join (h : Incidence R a) (g : Incidence S b) (x : X) :
    (fibers (join R S) x).card ≤ a*b := by
  have sub : fibers (join R S) x ⊆ (fibers R x).biUnion (fibers S) := by
    intro z hz
    obtain ⟨y,hy,hit⟩ := mem_fibers.mp hz
    exact mem_biUnion.mpr ⟨y,mem_fibers.mpr hy,mem_fibers.mpr hit⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  exact (sum_le_sum (s := fibers R x) (fun y _ => g.row y)).trans
    (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (h.row x))

theorem Incidence.chain (h : Incidence R a) (g : Incidence S b) : Incidence (join R S) (a*b) := by
  refine ⟨fiber_join h g,fun z => ?_⟩
  rw [mul_comm]
  refine (card_le_card ?_).trans (fiber_join g.rev h.rev z)
  intro x hx
  obtain ⟨y,u,v⟩ := mem_fibers.mp hx
  exact mem_fibers.mpr ⟨y,v,u⟩

private theorem fiber_or {T : X → Y → Prop} (h : Incidence R a) (g : Incidence T b) (x : X) :
    (fibers (fun x y => R x y ∨ T x y) x).card ≤ a+b := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add (h.row x) (g.row x)))
  exact fun _ hy => mem_union.mpr ((mem_fibers.mp hy).imp mem_fibers.mpr mem_fibers.mpr)

theorem Incidence.either {T : X → Y → Prop} (h : Incidence R a) (g : Incidence T b) :
    Incidence (fun x y => R x y ∨ T x y) (a+b) :=
  ⟨fiber_or h g,fiber_or h.rev g.rev⟩

theorem Incidence.cases {T : Z → Y → Prop} (h : Incidence R a) (g : Incidence T b) :
    Incidence (Sum.elim R T) (a+b) := by
  constructor
  · rintro (x|z)
    · exact (h.row x).trans (Nat.le_add_right _ _)
    · exact (g.row z).trans (Nat.le_add_left _ _)
  intro y
  let L := (fibers (flip R) y).image (Sum.inl : X → X ⊕ Z)
  let U := (fibers (flip T) y).image (Sum.inr : Z → X ⊕ Z)
  refine le_trans (card_le_card (t := L ∪ U) ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (h.col y)) (card_image_le.trans (g.col y))))
  rintro (x|z) hz
  · exact mem_union_left _ (mem_image_of_mem _ (mem_fibers.mpr (by have q := mem_fibers.mp hz; exact q)))
  exact mem_union_right _ (mem_image_of_mem _ (mem_fibers.mpr (by have q := mem_fibers.mp hz; exact q)))

theorem Incidence.labels (h : Incidence R a) (r : ℕ) :
    Incidence (fun i : Option (Fin r) × X => R i.2) ((r+1)*a) := by
  constructor
  · exact fun i => (h.row i.2).trans (Nat.le_mul_of_pos_left _ (by omega))
  intro y
  refine (card_le_card (t := (univ : Finset (Option (Fin r))) ×ˢ fibers (flip R) y) ?_).trans ?_
  · exact fun _ hi => mem_product.mpr ⟨mem_univ _,mem_fibers.mpr (by have q := mem_fibers.mp hi; exact q)⟩
  rw [card_product, card_univ, Fintype.card_option, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (h.col y)

theorem diagonal (X : Type) [Fintype X] : Incidence (Eq : X → X → Prop) 1 :=
  ⟨fun _ => card_le_one.mpr fun _ hy _ hz => (mem_fibers.mp hy).symm.trans (mem_fibers.mp hz),
   fun _ => card_le_one.mpr fun _ hy _ hz => (mem_fibers.mp hy).trans (mem_fibers.mp hz).symm⟩

def steps (A : X → X → Prop) : ℕ → X → X → Prop
  | 0 => Eq
  | n+1 => join A (steps A n)

theorem Incidence.steps_bound {A : X → X → Prop} (h : Incidence A a) (n : ℕ) :
    Incidence (steps A n) (a^n) := by
  induction n with
  | zero => rw [steps, pow_zero]; exact diagonal _
  | succ n ih => rw [steps, pow_succ']; exact h.chain ih

end
end MultiTotal.Holder
