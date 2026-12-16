import MultiPrepare.Cross
import MultiPrepare.Quota

/-! Round the directed choices as a flow, with one quota at each
remaining missed vertex. The same integral flow controls both the
load of a representative and the load of its entire core. -/

namespace MultiTotal.Prepare

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (R : Finset V) {d N μ : ℕ}

open Factor

variable {J : Type} [Fintype J] [DecidableEq J] (cell : V → Option J)

def across (X T : Finset V) := univ.filter fun e =>
  (G.a e ∈ X ∧ G.b e ∈ T) ∨ (G.b e ∈ X ∧ G.a e ∈ T)

structure Allocation (X : Finset V) (μ d : ℕ) (F : Finset E) : Prop where
  sub : F ⊆ options G R (X \ many G R d X)
  regular : ∀ x ∈ R, (G.star F x).card = if x ∈ X \ many G R d X then 1 else 0
  rep : ∀ x ∉ R, (G.star F x).card ≤ 3
  group : ∀ i, ((row (cell ∘ dst G R) F (some i)).card:ℝ) ≤ 40*μ*error d

theorem allocate (sets : J → Finset V)
    (mem : ∀ i x, x ∈ sets i ↔ cell x = some i)
    (dp : 0 < d) (mp : 0 < μ)
    (reg : ∀ x ∈ R, G.deg x = d) (cap : ∀ x, G.deg x ≤ d)
    {X : Finset V} (sub : X ⊆ R)
    (small : ∀ i, ((across G X (sets i)).card:ℝ) ≤ 19.08*μ*d*error d) :
    ∃ F, Allocation G R cell X μ d F := by
  let L := X \ many G R d X
  let A := options G R L
  let need (x : V) := if x ∈ L then 1 else 0
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have early (x) : need x ≤ (row (src G R) A x).card := by
    unfold need
    split
    · rename_i h
      have count : d ≤ 2*(row (src G R) A x).card := left_count G R reg sub h
      omega
    · exact Nat.zero_le _
  have frac (x) : (need x:ℝ) ≤ 2/(d:ℝ)*(row (src G R) A x).card := by
    unfold need
    split
    · rename_i h
      rw [Nat.cast_one,div_mul_eq_mul_div,le_div_iff₀ pos,one_mul]
      exact_mod_cast (show d ≤ 2*(row (src G R) A x).card from left_count G R reg sub h)
    · rw [Nat.cast_zero]
      positivity
  obtain ⟨F,inc,hit,one,all⟩ :=
    quota A (src G R) (dst G R) cell need _ early frac (by positivity)
  have incl : L ⊆ R := sdiff_subset.trans sub
  refine ⟨F,inc,?_,?_,?_⟩
  · intro x hx
    rw [outgoing G R incl inc hx]
    exact hit x
  · intro x hx
    have le : (row (dst G R) A x).card ≤ d := by
      rw [← incoming G R incl (show A ⊆ options G R L from Subset.rfl) hx]
      exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (cap x)
    have bound := (one x).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity : 0 ≤ 2/(d:ℝ))) le_rfl)
    rw [div_mul_cancel₀ _ pos.ne'] at bound
    rw [incoming G R incl inc hx]
    exact_mod_cast (show ((row (dst G R) F x).card:ℝ) ≤ 3 by linarith only [bound])
  · intro i
    have cover : row (cell ∘ dst G R) A (some i) ⊆ across G X (sets i) := by
      intro e he
      simp only [row,mem_filter] at he
      obtain ⟨ha,eq⟩ := he
      obtain ⟨h,_,join⟩ := orient G R incl ha
      have s : dst G R e ∈ sets i := (mem i _).mpr eq
      have t : src G R e ∈ X := (mem_sdiff.mp h).1
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases join with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl ⟨a.symm ▸ t,b.symm ▸ s⟩
      · exact Or.inr ⟨b.symm ▸ t,a.symm ▸ s⟩
    have h := (Nat.cast_le.mpr (card_le_card cover)).trans (small i)
    have unit : 1 ≤ error d := by simpa [error, Split.err] using Split.err_mono dp
    have base := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr mp) unit
    have eq : 2/(d:ℝ)*(19.08*μ*d*error d) = 38.16*μ*error d := by
      field_simp
      ring
    have bound := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/(d:ℝ))
    rw [eq] at bound
    linarith only [bound,base,all (some i)]

end
end MultiTotal.Prepare
