import MultiRestriction.Hits
import MultiEntry.ReserveResult

/-! Adjoin pairs of empty representatives. A private auxiliary pair
covers each such pair in every matching. Edge names of the auxiliary
graph are unchanged, including those in the reserve. -/

namespace MultiTotal.Printed

open Finset Iteration Restriction
open scoped Classical
noncomputable section

variable {V E : Type} (K : Type)

abbrev Point (V K : Type) := V ⊕ (K × Bool)

def graph (G : Graph V E) : Graph (Point V K) E where
  a e := .inl (G.a e)
  b e := .inl (G.b e)
  ne e h := G.ne e (Sum.inl.inj h)

def put : (V × V) ↪ (Point V K × Point V K) where
  toFun p := (.inl p.1,.inl p.2)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ eq; simpa using eq

def keep (D : Finset (V × V)) := D.map (put K)

variable {K} (G : Graph V E) (A : Finset E)

@[simp] theorem star_old (x : V) : (graph K G).star A (.inl x) = G.star A x := by
  ext e
  simp [Graph.Inc,graph]

@[simp] theorem star_new (z : K × Bool) : (graph K G).star A (.inr z) = ∅ := by
  ext e
  simp [Graph.Inc,graph]

theorem same_inside [Fintype E] (Y : Finset V) (W : Finset (K × Bool)) :
    (graph K G).inside (Y.disjSum W) = G.inside Y := by
  ext e
  simp [Graph.inside,graph]

theorem same_mass (Y : Finset V) (W : Finset (K × Bool)) :
    TotalColoring.Split.mass A (Factor.inSet (graph K G) (Y.disjSum W)) =
      TotalColoring.Split.mass A (Factor.inSet G Y) := by
  have eq : Factor.inSet (graph K G) (Y.disjSum W) = Factor.inSet G Y := by
    funext e
    simp [Factor.inSet,graph]
  rw [eq]

theorem same_load (Y : Finset V) (W : Finset (K × Bool)) :
    (∑ x ∈ Y.disjSum W, (((graph K G).star A x).card:ℝ)) =
      (∑ x ∈ Y, ((G.star A x).card:ℝ)) := by
  rw [sum_disjSum]
  simp

variable (K) [DecidableEq V] [DecidableEq K] [Fintype K]

def link (k : K) : Point V K × Point V K := (.inr (k,true),.inr (k,false))

def aux (D : Finset (V × V)) : Finset (Point V K × Point V K) :=
  keep K D ∪ univ.image (link K)

variable (D : Finset (V × V))

omit [DecidableEq V] [DecidableEq K] [Fintype K] in
theorem keep_mem (x y : Point V K) :
    (x,y) ∈ keep K D ↔ ∃ a b, (a,b) ∈ D ∧ x = .inl a ∧ y = .inl b := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hd,hxy⟩ := mem_map.mp h
    exact ⟨a,b,hd,(congrArg Prod.fst hxy).symm,(congrArg Prod.snd hxy).symm⟩
  · rintro ⟨a,b,h,rfl,rfl⟩
    exact mem_map.mpr ⟨(a,b),h,rfl⟩

theorem aux_mem (x y : Point V K) :
    (x,y) ∈ aux K D ↔ (∃ a b, (a,b) ∈ D ∧ x = .inl a ∧ y = .inl b) ∨
      ∃ k, x = .inr (k,true) ∧ y = .inr (k,false) := by
  rw [aux,mem_union,keep_mem]
  simp [link,eq_comm]

omit [Fintype K] in
@[simp] theorem keep_old (x : V) :
    pairStar (keep K D) (.inl x) = keep K (pairStar D x) := by
  ext ⟨a,b⟩
  cases a <;> cases b <;> simp [pairStar,keep_mem]

omit [Fintype K] in
@[simp] theorem keep_new (z : K × Bool) :
    pairStar (keep K D) (.inr z) = ∅ := by
  ext ⟨a,b⟩
  cases a <;> cases b <;> simp [pairStar,keep_mem]

@[simp] theorem aux_old (x : V) :
    pairStar (aux K D) (.inl x) = keep K (pairStar D x) := by
  ext ⟨a,b⟩
  cases a <;> cases b <;> simp [pairStar,aux_mem,keep_mem]

@[simp] theorem aux_new (k : K) (w : Bool) :
    pairStar (aux K D) (.inr (k,w)) = {link K k} := by
  ext ⟨a,b⟩
  rw [pairStar,mem_filter,aux_mem,mem_singleton]
  constructor
  · rintro ⟨(⟨x,y,_,rfl,rfl⟩ | ⟨l,rfl,rfl⟩),h⟩
    · simp at h
    · have eq : l = k := h.elim (fun h => congrArg Prod.fst (Sum.inr.inj h))
        (fun h => congrArg Prod.fst (Sum.inr.inj h))
      rw [eq]
      rfl
  · intro h
    simp only [link,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.inr ⟨_,rfl,rfl⟩,by cases w <;> simp⟩

theorem matching (F : Finset (V × V))
    (h : ∀ x, (G.star A x).card + (pairStar D x).card + (pairStar F x).card ≤ 1) :
    ∀ x, ((graph K G).star A x).card + (pairStar (aux K D) x).card +
      (pairStar (keep K F) x).card ≤ 1 := by
  rintro (x | ⟨k,w⟩)
  · rw [star_old,aux_old,keep_old]
    simpa only [keep,card_map] using h x
  · simp

variable {t : ℕ} (M : Fin t → Finset E) (U F : Fin t → Finset (V × V))

omit [DecidableEq V] [DecidableEq K] [Fintype K] in
theorem same_hits (Y : Finset V) (W : Finset (K × Bool)) :
    hits (graph K G) M (Y.disjSum W) = hits G M Y := by
  exact sum_congr rfl fun c _ => same_load G (M c) Y W

theorem same_misses (Y : Finset V) (W : Finset (K × Bool)) :
    misses (graph K G) M (fun c => aux K (U c)) (fun c => keep K (F c)) (Y.disjSum W) =
      misses G M U F Y := by
  unfold misses
  refine sum_congr rfl fun c _ => ?_
  rw [sum_disjSum]
  have zero (z : K × Bool) : 1 - (((graph K G).star (M c) (.inr z)).card:ℝ) -
      (pairStar (aux K (U c)) (.inr z)).card - (pairStar (keep K (F c)) (.inr z)).card = 0 := by
    obtain ⟨k,w⟩ := z
    simp
  simp only [zero,sum_const_zero,add_zero]
  simp only [star_old,aux_old,keep_old]
  simp only [keep,card_map]

end
end MultiTotal.Printed
