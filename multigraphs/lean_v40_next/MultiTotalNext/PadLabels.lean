import MultiTotalNext.PadParts
import MultiTotal.Simple

/-!
## Incidence classes for the split in Lemma 7.5

The index set consists of parts. A fixed point of the involution is an
ordinary core. For a paired core both indices see the same total number
of edges to the core, but label their own shores separately. The bound
counts incidences in the star of the vertex, with parallel copies.
-/

namespace MultiTotal

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

structure PadClasses {V E : Type} (G : Graph V E) (I : Type) where
  parts : Parts I V
  original : E → Prop
  exterior : V → Prop
  undersized : I → Prop
  small : I → Prop

namespace PadClasses

variable {V E I : Type} [Fintype E] {G : Graph V E} (C : PadClasses G I)
    {d : ℕ} {τ : ℝ}

/-- The destination is an original vertex in the indicated part. -/
def shore (x : V) (i : I) := (G.star univ x).filter fun e =>
  C.original e ∧ G.other x e ∈ C.parts.part i

def core (x : V) (i : I) := C.shore x i ∪ C.shore x (C.parts.opposite i)

def marked (x : V) (e : E) : Prop :=
  ∃ i, C.parts.opposite i = i ∧ C.undersized i ∧ e ∈ C.shore x i

theorem shore_unique {x : V} {e : E} {i j : I} (a : e ∈ C.shore x i)
    (b : e ∈ C.shore x j) : i = j :=
  C.parts.unique (mem_filter.mp a).2.2 (mem_filter.mp b).2.2

theorem core_opposite (x : V) (i : I) : C.core x (C.parts.opposite i) = C.core x i := by
  rw [core, C.parts.inv i, union_comm, core]

theorem marked_same {x : V} {e f : E} {i : I} (a : e ∈ C.shore x i)
    (b : f ∈ C.shore x i) : C.marked x e ↔ C.marked x f := by
  constructor
  · rintro ⟨j, h, u, hj⟩
    obtain rfl := C.shore_unique hj a
    exact ⟨_, h, u, b⟩
  · rintro ⟨j, h, u, hj⟩
    obtain rfl := C.shore_unique hj b
    exact ⟨_, h, u, a⟩

private theorem load (x : V) (S : Finset I) (f : I → I) (inj : Function.Injective f) :
    (∑ i ∈ S, (C.shore x (f i)).card) ≤ G.deg x := by
  have dis : (S : Set I).PairwiseDisjoint (fun i => C.shore x (f i)) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ a b => ne (inj (C.shore_unique a b))
  rw [← card_biUnion dis]
  refine card_le_card fun e he => ?_
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hi).1

theorem core_load (x : V) (S : Finset I) :
    (∑ i ∈ S, (C.core x i).card) ≤ 2 * G.deg x := by
  rw [two_mul]
  refine le_trans (sum_le_sum fun i _ => card_union_le (C.shore x i)
    (C.shore x (C.parts.opposite i))) ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add (C.load x S id Function.injective_id)
    (C.load x S _ C.parts.inv.injective)

variable [Fintype I]

/-- The parameter τ is θ₁γ₁. Count both indices even when only one shore
of a bipartite core receives many edges. -/
def heavy (τ : ℝ) (d : ℕ) (x : V) := univ.filter fun i =>
  (C.small i ∨ C.small (C.parts.opposite i)) ∧ τ * d / 100 ≤ ((C.core x i).card : ℝ)

theorem heavy_opposite (x : V) (i : I) :
    C.parts.opposite i ∈ C.heavy τ d x ↔ i ∈ C.heavy τ d x := by
  simp only [heavy, mem_filter, mem_univ, C.parts.inv i, core_opposite, or_comm]

theorem heavy_size (hp : 0 < τ) (hd : 0 < d) {x : V} (bound : G.deg x ≤ d) :
    (C.heavy τ d x).card ≤ ⌊200 / τ⌋₊ := by
  have count : ((C.heavy τ d x).card : ℝ) * (τ * d / 100) ≤ 2 * (d : ℝ) := by
    calc
      _ = ∑ _i ∈ C.heavy τ d x, τ * d / 100 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ C.heavy τ d x, ((C.core x i).card : ℝ) :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2.2
      _ ≤ 2 * (d : ℝ) := by
        exact_mod_cast (C.core_load x (C.heavy τ d x)).trans (Nat.mul_le_mul_left 2 bound)
  apply Nat.le_floor
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  linarith only [count]

/-- One bit marks edges to undersized ordinary cores. The second
coordinate has a label for each heavy shore and two spare values. -/
abbrev Label (τ : ℝ) := Bool × Option (Option (Fin ⌊200 / τ⌋₊))

theorem label_size (hp : 0 < τ) : (Fintype.card (Label τ) : ℝ) ≤ 400 / τ + 4 := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_option,
    Fintype.card_fin]
  push_cast
  rw [show 400 / τ = 2 * (200 / τ) by ring]
  linarith only [Nat.floor_le (show 0 ≤ 200 / τ by positivity)]

structure Refines (τ : ℝ) (d : ℕ) (lab : V → E → Label τ) : Prop where
  mark : ∀ x e f, lab x e = lab x f → (C.marked x e ↔ C.marked x f)
  boundary : ∀ x, ¬ C.exterior x → ∀ e f, lab x e = lab x f → (C.original e ↔ C.original f)
  exact_shore : ∀ x, C.exterior x → ∀ i ∈ C.heavy τ d x, ∀ e ∈ C.shore x i, ∀ f,
    lab x e = lab x f ↔ f ∈ C.shore x i

private def dest (τ : ℝ) (d : ℕ) (x : V) (e : E) : Option ↥(C.heavy τ d x) :=
  if h : ∃ i : C.heavy τ d x, e ∈ C.shore x i.val then some h.choose else none

private theorem dest_eq {x : V} {e : E} (i : C.heavy τ d x) :
    C.dest τ d x e = some i ↔ e ∈ C.shore x i.val := by
  unfold dest
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec,
      fun he => Subtype.ext (C.shore_unique h.choose_spec he)⟩
  next h => exact iff_of_false (by simp) (fun he => h ⟨i, he⟩)

theorem labels (hp : 0 < τ) (hd : 0 < d) (bound : ∀ x, G.deg x ≤ d) :
    ∃ lab : V → E → Label τ, C.Refines τ d lab := by
  let code (x : V) : ↥(C.heavy τ d x) ↪ Fin ⌊200 / τ⌋₊ :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb
      (by rw [Fintype.card_coe]; exact C.heavy_size hp hd (bound x)))
  let lab (x : V) (e : E) : Label τ := (decide (C.marked x e),
    if C.exterior x then some ((C.dest τ d x e).map (code x))
    else if C.original e then none else some none)
  refine ⟨lab, ?_, ?_, ?_⟩
  · intro x e f eq
    have same := congrArg Prod.fst eq
    by_cases a : C.marked x e <;> by_cases b : C.marked x f <;> simp [lab, a, b] at same ⊢
  · intro x hx e f eq
    have same := congrArg Prod.snd eq
    by_cases a : C.original e <;> by_cases b : C.original f <;> simp [lab, hx, a, b] at same ⊢
  intro x hx i hi e he f
  let j : C.heavy τ d x := ⟨i, hi⟩
  have left : C.dest τ d x e = some j := (C.dest_eq j).mpr he
  constructor
  · intro eq
    have same := congrArg Prod.snd eq
    simp only [lab, hx, ↓reduceIte, left, Option.some.injEq] at same
    apply (C.dest_eq j).mp
    exact (Option.map_injective (code x).injective same).symm
  · intro hf
    have right : C.dest τ d x f = some j := (C.dest_eq j).mpr hf
    simp [lab, hx, left, right, C.marked_same he hf]

end PadClasses
end
end MultiTotal
