import MultiCopies.BaseCounts

/-! Regular names in each slice and the added vertical names have
disjoint supports on vertex pairs when every added name crosses slices.
The degree is the sum of the two star sizes. -/

namespace MultiTotal.Layers

open Finset
open scoped Classical
noncomputable section

variable {V E F K : Type}

def vertical (E : Type) (B : Finset F) : Finset ((K × E) ⊕ F) :=
  (∅ : Finset (K × E)).disjSum B

@[simp] theorem inl_notMem_vertical (B : Finset F) (z : K × E) :
    Sum.inl z ∉ vertical E B := by simp [vertical]

@[simp] theorem inr_mem_vertical (E K : Type) (B : Finset F) (f : F) :
    Sum.inr f ∈ vertical (K := K) E B ↔ f ∈ B := by simp [vertical]

def active (K : Type) [Fintype K] (A : Finset E) (B : Finset F) :=
  copies K F A ∪ vertical (K := K) E B

variable (G : Graph V E) (H : Graph (K × V) F) (A : Finset E) (B : Finset F)

theorem star_vertical (x : K × V) :
    (graph G H).star (vertical E B) x = vertical E (H.star B x) := by
  ext e
  cases e <;> simp

variable [Fintype K]

theorem copies_vertical_disjoint (K : Type) [Fintype K] (A : Finset E) (B : Finset F) :
    Disjoint (copies K F A) (vertical E B) := by
  rw [disjoint_left]
  rintro (z | f) ha hb
  · exact inl_notMem_vertical B z hb
  · exact inr_notMem_copies K A f ha

@[simp] theorem inl_mem_active (k : K) (e : E) :
    Sum.inl (k,e) ∈ active K A B ↔ e ∈ A := by simp [active]

@[simp] theorem inr_mem_active (K : Type) [Fintype K] (A : Finset E) (B : Finset F) (f : F) :
    Sum.inr f ∈ active K A B ↔ f ∈ B := by simp [active]

theorem active_eq (K : Type) [Fintype K] [DecidableEq ((K × E) ⊕ F)]
    (A : Finset E) (B : Finset F) : active K A B = copies K F A ∪ vertical E B := by
  ext e
  rcases e with ⟨k,e⟩ | f <;> simp

theorem active_star (k : K) (x : V) :
    (graph G H).star (active K A B) (k,x) =
      ((G.star A x).map (put k)).disjSum (H.star B (k,x)) := by
  ext e
  rcases e with ⟨l,e⟩ | f
  · rw [Graph.mem_star,inl_mem_active,inc_inl,inl_mem_disjSum,mem_map_put,Graph.mem_star]
    exact and_left_comm
  · rw [Graph.mem_star,inr_mem_active,inc_inr,inr_mem_disjSum,Graph.mem_star]

theorem active_degree (k : K) (x : V) :
    ((graph G H).star (active K A B) (k,x)).card =
      (G.star A x).card + (H.star B (k,x)).card := by
  rw [active_star,card_disjSum,card_map]

variable [Fintype E] [Fintype F] [DecidableEq K] [DecidableEq E] [DecidableEq F]

theorem bundle_vertical (x y : K × V) :
    (graph G H).bundle x y ∩ vertical E B = vertical E (H.bundle x y ∩ B) := by
  ext e
  cases e <;> simp [Graph.bundle]

omit [Fintype K] [DecidableEq K] in
private theorem no_vertical (cross : ∀ f ∈ B, (H.a f).1 ≠ (H.b f).1)
    (k : K) (x y : V) : H.bundle (k,x) (k,y) ∩ B = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨join,hit⟩ := mem_inter.mp hf
  simp only [Graph.bundle,mem_filter,mem_univ,true_and] at join
  obtain ⟨ne,a,b⟩ := join
  rcases a with a | a <;> rcases b with b | b
  · exact ne (a.symm.trans b)
  · exact cross f hit (by rw [a,b])
  · exact cross f hit (by rw [a,b])
  · exact ne (a.symm.trans b)

theorem active_mult (R : Finset V) (μ : ℕ)
    (old : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y ∩ A).card ≤ μ)
    (cross : ∀ f ∈ B, (H.a f).1 ≠ (H.b f).1)
    (hm : ∀ x y, (H.bundle x y ∩ B).card ≤ μ)
    (x : K × V) (hx : x.2 ∈ R) (y : K × V) (hy : y.2 ∈ R) :
    ((graph G H).bundle x y ∩ active K A B).card ≤ μ := by
  rw [active_eq,inter_union_distrib_left,bundle_vertical]
  rcases x with ⟨k,x⟩
  rcases y with ⟨l,y⟩
  by_cases eq : k = l
  · subst l
    rw [no_vertical H B cross]
    have empty : vertical (K := K) E (∅ : Finset F) = ∅ := by simp [vertical]
    rw [empty,union_empty,bundle_copies_card]
    exact old x hx y hy
  · rw [bundle_copies_other G H A eq,empty_union,vertical,card_disjSum,card_empty,zero_add]
    exact hm _ _

end
end MultiTotal.Layers
