import MultiTotalNext.ProtectCopies

/-! The simple edges that restore the regular degree consume at most
the allowed density slack in every small set, even across many copies. -/

namespace MultiTotal.Graph

open Finset SimpleGraph TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {G : Graph V E}

theorem repeated_gap [Fintype I] {N : ℕ} {a : ℝ}
    (h : ∀ U : Finset V, U.card ≤ N → 2*((G.inside U).card:ℝ) ≤ a*U.card)
    (S : Finset (I × V)) (sm : S.card ≤ N) :
    2*(((repeated I G).inside S).card:ℝ) ≤ a*S.card := by
  rw [G.repeated_inside, ← slice_total S,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  apply h
  have b := single_le_sum (f := fun j => (sliceAt S j).card) (fun _ _ => Nat.zero_le _) hi
  rw [slice_total] at b
  exact b.trans sm

variable (G) {d : ℕ} [NeZero d] (q : V → ℕ)

def restored (d : ℕ) [NeZero d] :=
  (repeated (Copies d) G).overlay (simpleNames (joins (d := d) q))

/-- The extra names incident at each vertex are exactly its deficit. -/
theorem restored_degree (low : ∀ x, q x ≤ d) (i : Copies d) (x : V) :
    (G.restored (d := d) q).deg (i,x) = G.deg x + q x := by
  rw [restored,overlay_deg,repeated_deg,joins_deg q low]

theorem restored_mu {m : ℕ} (hm : G.mu ≤ m) (pos : 1 ≤ m) :
    (G.restored (d := d) q).mu ≤ m := by
  apply overlay_mu _ _ (G.repeated_mu hm) ((simpleNames_mu _).trans pos)
  intro e
  apply repeated_separate
  have adj := simpleNames_adj (joins (d := d) q) e
  exact fun eq => adj.2.1 (congrArg Prod.fst eq)

theorem restored_gap (low : ∀ x, q x ≤ d) {N : ℕ} {a w : ℝ}
    (cap : ∀ x, (q x:ℝ) ≤ w)
    (h : ∀ U : Finset V, U.card ≤ N → 2*((G.inside U).card:ℝ) ≤ a*U.card)
    (S : Finset (Copies d × V)) (sm : S.card ≤ N) :
    2*(((G.restored (d := d) q).inside S).card:ℝ) ≤ (a+w)*S.card := by
  let H := simpleNames (joins (d := d) q)
  have cost : 2*((H.inside S).card:ℝ) ≤ w*S.card := by
    calc
      _ ≤ ∑ v ∈ S, (H.deg v:ℝ) := by
        rw [← Nat.cast_sum, H.sum_inside,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ ∑ _v ∈ S, w := sum_le_sum fun v _ => by
        rw [show H.deg v = q v.2 from joins_deg q low v.1 v.2]
        exact cap _
      _ = _ := by simp [mul_comm]
  rw [restored,overlay_inside,Nat.cast_add,mul_add,add_mul]
  exact add_le_add (repeated_gap h S sm) cost

theorem restore_regular {k N : ℕ} {β w : ℝ} (low : ∀ x, q x ≤ d)
    (reg : ∀ x, G.deg x + q x = k) (hm : G.mu ≤ 2) (cap : ∀ x, (q x:ℝ) ≤ w)
    (cost : 2*w ≤ β*k/6)
    (gap : ∀ U : Finset V, U.card ≤ N →
      2*((G.inside U).card:ℝ) ≤ ((1-β/2)*k+w)*U.card) :
    let H := G.restored (d := d) q
    (∀ v, H.deg v = k) ∧ H.mu ≤ 2 ∧
      ∀ S : Finset (Copies d × V), S.card ≤ N → 2*((H.inside S).card:ℝ) ≤ (1-β/3)*k*S.card := by
  refine ⟨fun v => (G.restored_degree q low v.1 v.2).trans (reg _),
    G.restored_mu q hm (by decide),?_⟩
  intro S sm
  apply (G.restored_gap q low cap gap S sm).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [cost]) (Nat.cast_nonneg _)

end
end MultiTotal.Graph
