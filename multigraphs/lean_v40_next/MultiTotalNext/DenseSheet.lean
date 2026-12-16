import MultiTotalNext.DenseScales
import MultiTotalNext.DenseWalks
import MultiTotalNext.DenseStop

/-! Symmetric partitions for graphs on at most M times the normalized degree.
Adapted from V64SheetPartition in Overfull,
commit 318aa42fafb03caed4bfacd8c680791283c40fe3. -/

namespace Overfull.V64.WidePartition

open Overfull.V64.WeightedPartition

open Finset Overfull.Partition Overfull.V64.WeightedRefinement Overfull.Refinement
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

private theorem surviving_walks {r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    {d N t a : ℝ} (s : WalkScale) (W : Finset (V × Bool))
    (hN : (Fintype.card V : ℝ) ≤ N) (Np : 0 < N) (dp : 0 < d) (dN : d ≤ N)
    (tiny : 128*s.ρ*N ≤ d) (tp : 0 < t)
    (height : 128/(8*t) < (s.height : ℝ)) (ap : 0 < a) (ar : a < s.ρ)
    (bounds : ∀ x ∈ W, d-a*N ≤ (row (sheetWeight G) W x : ℝ)/r ∧
      (row (sheetWeight G) W x : ℝ)/r ≤ d)
    (balanced : Balanced (sheetWeight G) W d (t/2*N^2) r) (x z : W)
    (opp : x.val.2 ≠ z.val.2) :
    s.b * N^(s.length-1) ≤ (((DoubleCover.cover (WeightedWalks.heavyGraph
        (WeightedWalks.bundleWeights G hr cap) s.rho_pos)).induce
        (↑W : Set (V × Bool))).finsetWalkLength s.length x z).card := by
  let e := Function.Embedding.subtype (fun x => x ∈ W)
  have whole : (univ : Finset W).map e = W := by ext v; simp [e]
  have deg : ∀ y : W, d-2*(a/2)*N ≤ WeightedWalks.row
      (WeightedWalks.sheetCellWeights (WeightedWalks.bundleWeights G hr cap) W) univ y ∧
      WeightedWalks.row (WeightedWalks.sheetCellWeights (WeightedWalks.bundleWeights G hr cap) W)
        univ y ≤ d := by
    intro y
    rw [normalized_row, whole, show 2*(a/2)=a by ring]
    exact bounds _ y.property
  have cuts (U : Finset W) (left : d/40 ≤ (U.card : ℝ)) (right : d/40 ≤ ((univ \ U).card : ℝ)) :
      (8*t/16)*N^2 ≤ WeightedWalks.between
        (WeightedWalks.sheetCellWeights (WeightedWalks.bundleWeights G hr cap) W)
        U (univ \ U) := by
    have complement : (univ \ U).map e = W \ U.map e := by rw [map_sdiff, whole]
    have sub : U.map e ⊆ W := (map_subset_map.mpr (subset_univ U)).trans (le_of_eq whole)
    have h := balanced (U.map e) sub (by simpa using left) (by rwa [← complement, card_map])
    rw [normalized_cut, complement]
    convert h using 1
    ring
  simpa [WalkScale.b, WalkScale.length] using
    (WideWalks.partition_walks (WeightedWalks.bundleWeights G hr cap) W hN Np
      s.rho_pos dp dN tiny (δ := 8*t) (η := a/2) (by positivity) height s.height_rho
      (by positivity) (by linarith) deg cuts x z opp)

universe u v

/-- All estimates before projection to the ordinary and bipartite base cores.
Here `a*N` bounds the normalized degree loss in each surviving cell. -/
theorem wide_sheet (M : ℕ) (mp : 0 < M) (ξ : ℝ → ℝ → ℕ → ℝ) {c : ℝ} (cp : 0 < c)
    (pos : ∀ b ρ L, 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → 3 ≤ L → Odd L → 0 < ξ b ρ L) :
    ∃ ε > (0:ℝ), ∃ scales : Fin (20*M) → WalkScale,
      ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E]
        (G : Multigraph V E) (r Δ : ℕ) (hr : 0 < r) (_hp : 0 < Δ) (cap : G.MultiplicityLE r),
        let d := (Δ : ℝ)/r
        let N := (M:ℝ)*d
        G.maxDegree ≤ Δ → (Fintype.card V : ℝ) ≤ N →
        (∑ v, ((Δ-G.degree v : ℕ) : ℝ)) ≤ ε*N*Δ →
        ∃ (j : Fin (20*M)) (a : ℝ) (I : Type) (eqI : DecidableEq I)
          (cell : V × Bool → I) (D : Finset (V × Bool)), letI := eqI
          let s := scales j
          0 < a ∧ a < ξ s.b s.ρ s.length ∧ a < c/100 ∧ a < 1/100 ∧
          Stable cell exchange ∧ (D.card : ℝ) ≤ a*N/2 ∧
          (∀ v, exchange v ∈ D ↔ v ∈ D) ∧
          (∀ x ∉ D, d-a*N ≤ (row (sheetWeight G) (fiber cell (cell x) \ D) x : ℝ)/r) ∧
          ∀ i, let W := fiber cell i \ D
            ∀ x z : W, x.val.2 ≠ z.val.2 →
              s.b * N^(s.length-1) ≤ (((DoubleCover.cover (WeightedWalks.heavyGraph
                (WeightedWalks.bundleWeights G hr cap) s.rho_pos)).induce
                (↑W : Set (V × Bool))).finsetWalkLength s.length x z).card := by
  classical
  obtain ⟨t,a,s,valid,tiny,steps⟩ := wide_walk_scales M mp ξ cp pos
  refine ⟨t 0/2, by linarith [(valid 0).1], s, ?_⟩
  intro V E _ _ _ G r Δ hr hp cap d N degree range deficiency
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have dp : 0 < d := div_pos (by exact_mod_cast hp) rp
  have Np : 0 < N := by unfold N; positivity
  have dN : d ≤ N := le_mul_of_one_le_left dp.le (by exact_mod_cast mp)
  have deg (v : V) : G.degree v ≤ Δ := (G.degree_le_maxDegree v).trans degree
  have rowBound (x : V × Bool) : (row (sheetWeight G) univ x : ℝ)/r ≤ d := by
    rw [full_sheet_row]
    exact div_le_div_of_nonneg_right (by exact_mod_cast deg _) rp.le
  have initial : loss (sheetWeight G) (fun _ => ()) d r ≤ t 0*N^2 := by
    rw [initial_sheet_loss G deg]
    apply (div_le_iff₀ rp).mpr
    have upper := (div_le_iff₀ rp).mp dN
    have prod := mul_le_mul_of_nonneg_left upper (mul_nonneg (valid 0).1.le Np.le)
    nlinarith only [deficiency,prod]
  have maxWeight (x y : V × Bool) : (sheetWeight G (x,y) : ℝ) ≤ r := by
    exact_mod_cast sheet_cap G cap x y
  have swap (x y : V × Bool) : sheetWeight G (exchange x, exchange y) = sheetWeight G (x,y) := by
    rcases x with ⟨u,b⟩; rcases y with ⟨v,e⟩; cases b <;> cases e <;> rfl
  have grow (j : ℕ) (hj : j < 20*M) : 2*t j ≤ t (j+1) := by
    obtain ⟨ap,sq,gap,_,_,_,small,_⟩ := steps ⟨j,hj⟩
    change 0 < a j at ap
    change 324*t j = a j ^ 2 at sq
    change 8*a j < t (j+1) at gap
    change a j < 1/100 at small
    nlinarith
  obtain ⟨j,hj,I,eqI,cell,stable,budget,cuts⟩ := wide_stop M mp (sheetWeight G) (sheet_symm G)
    exchange (fun ⟨v,b⟩ => by cases b <;> rfl) swap N d r Np rp
    (by simp [Fintype.card_prod]; linarith) rfl dp maxWeight rowBound t
    (fun j => (valid j).1) grow tiny initial
  let _ := eqI
  let index : Fin (20*M) := ⟨j,hj⟩
  obtain ⟨ap,sq,gap,eps,ac,ar,small,thin,height⟩ := steps index
  let h := a j*N/2
  have hpos : 0 < h := div_pos (mul_pos ap Np) (by norm_num)
  have square : 81*t j*N^2 ≤ h^2 := by
    change 324*t j = a j ^ 2 at sq
    dsimp [h]
    nlinarith only [congrArg (fun x : ℝ => x*N^2) sq]
  let D := deleted (sheetWeight G) cell d r h
  have Dsize := deleted_card (sheetWeight G) cell rp hpos rowBound (budget.trans square)
  have rows (x : V × Bool) (hx : x ∉ D) :
      d-a j*N ≤ (row (sheetWeight G) (fiber cell (cell x) \ D) x : ℝ)/r := by
    simpa [h, show 2*(a j*N/2)=a j*N by ring] using
      surviving_row (sheetWeight G) cell rp maxWeight Dsize hx
  refine ⟨index,a j,I,eqI,cell,D,ap,eps,ac,small,stable,Dsize,
    deleted_invariant _ _ _ stable swap _ _ _,rows,?_⟩
  intro i W x z opp
  have thin' : 128*(s index).ρ*N ≤ d := by
    rw [show N = M*d by rfl, ← mul_assoc]
    exact mul_le_of_le_one_left dp.le thin
  apply surviving_walks G hr cap (s index) W range Np dp dN thin' (valid (j+1)).1
    height ap ar _ _ x z opp
  · intro y hy
    obtain ⟨label,alive⟩ := mem_sdiff.mp hy
    have eq := (mem_filter.mp label).2
    exact ⟨by simpa [W,eq] using rows y alive,
      (div_le_div_of_nonneg_right (by exact_mod_cast
        (sum_le_sum_of_subset_of_nonneg (f := fun z => sheetWeight G (y,z))
          (subset_univ W) (by simp))) rp.le).trans (rowBound y)⟩
  · have cut := balanced_after_deletion (sheetWeight G) (sheet_symm G) (fiber cell i) D dp.le rp
      rowBound Dsize (cuts i)
    intro S sub hs ht
    apply le_trans _ (cut S sub hs ht)
    change 8*a j < t (j+1) at gap
    have hle := mul_le_mul_of_nonneg_left dN hpos.le
    dsimp [h] at hle ⊢
    nlinarith only [hle,mul_le_mul_of_nonneg_right
      (show a j ≤ t (j+1) by linarith [show 0<a j from ap]) (sq_nonneg N)]

end Overfull.V64.WidePartition
