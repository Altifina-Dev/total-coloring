import TotalColoring.EdmondsCopies

/-! Restrict a perfect matching of the doubled graph to the first
copy. A missing vertex is exactly a vertex using its link. -/

namespace TotalColoring.Edmonds

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {l r : E → V} {a b : ℝ}

def Matching (l r : E → V) (M : Finset E) :=
  ∀ x, (M ∩ cross l r {x}).card ≤ 1

def Miss (l r : E → V) (M : Finset E) (x : V) :=
  M ∩ cross l r {x} = ∅

def original (M : Finset ((Bool × E) ⊕ V)) :=
  univ.filter fun e => Sum.inl (false, e) ∈ M

omit [Fintype V] in
@[simp] theorem mem_original {M : Finset ((Bool × E) ⊕ V)} {e : E} :
    e ∈ original M ↔ Sum.inl (false, e) ∈ M := by
  simp [original]

variable {M : Finset ((Bool × E) ⊕ V)}

private theorem see (l r : E → V) (M : Finset ((Bool × E) ⊕ V)) (x : V) (e : E) :
    Sum.inl (false, e) ∈ M ∩ cross (first l) (last r) {(false, x)} ↔
      e ∈ original M ∩ cross l r {x} := by
  simp [first, last]

theorem Perfect.original_matching (h : Perfect (first l) (last r) (cost a b) M) :
    Matching l r (original M) := by
  intro x
  rw [← h.2 (false, x)]
  apply card_le_card_of_injOn (fun e => Sum.inl (false, e))
  · exact fun e he => (see l r M x e).mpr he
  · intro e _ f _ eq
    simpa using eq

theorem Perfect.original_miss (h : Perfect (first l) (last r) (cost a b) M) (x : V) :
    Miss l r (original M) x ↔ Sum.inr x ∈ M := by
  obtain ⟨e, he⟩ := card_eq_one.mp (h.2 (false, x))
  have hit : e ∈ M ∩ cross (first l) (last r) {(false, x)} := by simp [he]
  constructor
  · intro no
    rcases e with ⟨⟨_ | _, f⟩⟩ | y
    · have mem := (see l r M x f).mp hit
      rw [show original M ∩ cross l r {x} = ∅ from no] at mem
      exact False.elim (notMem_empty _ mem)
    · simp [first, last] at hit
    · simp [first, last] at hit
      exact hit.2 ▸ hit.1
  · intro link
    have mem : Sum.inr x ∈ M ∩ cross (first l) (last r) {(false, x)} := by
      simp [link, first, last]
    rw [he, mem_singleton] at mem
    apply eq_empty_of_forall_notMem
    intro f hf
    have hx := (see l r M x f).mpr hf
    simp [he, ← mem] at hx

def Uniform (l r : E → V) (a b : ℝ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (f : Ω → Finset E),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, 0 < p i → Matching l r (f i)) ∧
    (∀ e, (∑ i, if e ∈ f i then p i else 0) = a) ∧
    ∀ x, (∑ i, if Miss l r (f i) x then p i else 0) = b

theorem restrict (h : Decomposes (first l) (last r) (cost a b)) : Uniform l r a b := by
  obtain ⟨p, hp, perfect⟩ := h
  refine ⟨_, inferInstance, p, original, hp.1, hp.2.1, fun M hm =>
    (perfect M hm).original_matching, ?_, ?_⟩
  · intro e
    simpa only [mem_original, cost] using hp.2.2 (Sum.inl (false, e))
  · intro x
    change _ = (cost a b (Sum.inr x : (Bool × E) ⊕ V))
    rw [← hp.2.2]
    apply sum_congr rfl
    intro M _
    by_cases hz : p M = 0
    · simp [hz]
    · simp only [(perfect M ((hp.1 M).lt_of_ne (Ne.symm hz))).original_miss x]

end
end TotalColoring.Edmonds
