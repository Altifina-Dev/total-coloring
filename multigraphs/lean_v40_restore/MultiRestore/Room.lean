import MultiFactors.Ground
import MultiFactors.Track

/-! Supply of original names for directed erasures at regular vertices,
and the degree bound for representatives that receive such erasures. -/

namespace MultiTotal.Restore

open Finset Division

variable {V E : Type} [DecidableEq E]

theorem room (G : Graph V E) (A D : Finset E) (m : V → ℕ) (R : Finset V)
    {g q : ℕ} {a : ℝ} (qg : q ≤ g)
    (reg : ∀ x ∈ R, (G.star A x).card = g-q + m x)
    (few : ∀ x ∈ R, ((G.star (A \ D) x).card:ℝ) ≤ a)
    (small : (q:ℝ)+a ≤ (g:ℝ)/4) :
    ∀ x ∈ R, 3*(g:ℝ)/4 + m x ≤ ((G.star (A ∩ D) x).card:ℝ) := by
  intro x hx
  have cover : G.star A x ⊆ G.star (A \ D) x ∪ G.star (A ∩ D) x := by
    intro e he
    obtain ⟨hit,inc⟩ := G.mem_star.mp he
    by_cases hd : e ∈ D
    · exact mem_union_right _ (G.mem_star.mpr ⟨mem_inter.mpr ⟨hit,hd⟩,inc⟩)
    · exact mem_union_left _ (G.mem_star.mpr ⟨mem_sdiff.mpr ⟨hit,hd⟩,inc⟩)
  have size := Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card cover).trans (card_union_le _ _))
  rw [reg x hx,Nat.cast_add,Nat.cast_sub qg,Nat.cast_add] at size
  linarith only [size,few x hx,small]

variable [Fintype V] [Fintype E] [DecidableEq V]
    {J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p} {T : Frame P C}
    {g j : ℕ} {b e η : ℝ}

theorem rep (D : Finset E) {A B : Finset E} (sub : A ⊆ B)
    (h : T.Track B g j b e) (ground : T.Ground j b η) (ee : e ≤ T.ε)
    (gp : 0 < g) (x : V) (out : x ∉ P.X ∪ P.W) :
    ((G.star (A ∩ D) x).card:ℝ) ≤ 0.005*g := by
  have sub' : G.star (A ∩ D) x ⊆ G.star B x :=
    fun _ he => G.mem_star.mpr
      ⟨sub (mem_inter.mp (G.mem_star.mp he).1).1,(G.mem_star.mp he).2⟩
  apply (Nat.cast_le.mpr (card_le_card sub')).trans
  apply (div_le_iff₀ (by positivity : 0 < (g:ℝ))).mp
  have bound := ground.rep x (fun hx => out (mem_union_left _ hx))
    (fun hx => out (mem_union_right _ hx))
  linarith only [(abs_le.mp (h.degree x)).2,ee,bound.trans (min_le_left _ _)]

end MultiTotal.Restore
