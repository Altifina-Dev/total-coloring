import Overfull.V64PartitionScales

/-! A finite choice of tolerances and walk lengths for each fixed order ratio.
Adapted from PartitionScales and V64PartitionScales in Overfull,
commit 318aa42fafb03caed4bfacd8c680791283c40fe3. -/

namespace Overfull.V64.WidePartition

open Overfull.V64.WeightedPartition Overfull.Partition

theorem wide_scales (K : ℕ) {z : ℝ} (zp : 0 < z) (zs : z ≤ 1/1000000) (ε : ℝ → ℕ → ℝ)
    (pos : ∀ b L, 0 < b → b ≤ 1 → 3 ≤ L → Odd L → 0 < ε b L) :
    ∃ t a : ℕ → ℝ, (∀ j, 0 < t j ∧ t j < z) ∧ Monotone t ∧
      ∀ j < K, t j < t (j+1) ∧ 0 < a j ∧ 324*t j = (a j)^2 ∧
        8*a j < t (j+1) ∧ a j < ε (scaleCoefficient (t (j+1))) (scaleLength (t (j+1))) ∧
        a j < 1/100 := by
  let q (x : ℝ) := min (x/8) (min (ε (scaleCoefficient x) (scaleLength x)) (1/100))
  have facts (x : ℝ) (hx : 0 < x) (h₁ : x ≤ 1) :
      0 < q x ∧ q x ≤ x/8 ∧ q x ≤ ε (scaleCoefficient x) (scaleLength x) ∧ q x ≤ 1/100 := by
    have b := scaleCoefficient_mem hx h₁
    have l := scaleLength_spec x
    have e := pos _ _ b.1 b.2 l.1 l.2.1
    exact ⟨lt_min (by positivity) (lt_min e (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let f (x : ℝ) := (q x/36)^2
  have falls (x : ℝ) (hx : 0 < x) (h₁ : x ≤ 1) : 0 < f x ∧ f x < x := by
    obtain ⟨hq,hqx,_,hq₁⟩ := facts x hx h₁
    dsimp [f]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hq₁ hq.le]
  let rev : ℕ → ℝ := Nat.rec (z/2) (fun _ x => f x)
  have valid (n : ℕ) : 0 < rev n ∧ rev n < z := by
    induction n with
    | zero => change 0 < z/2 ∧ z/2 < z; constructor <;> linarith
    | succ n ih =>
      have dec := falls _ ih.1 (by linarith [ih.2])
      exact ⟨dec.1, dec.2.trans ih.2⟩
  have dec (n : ℕ) : rev (n+1) < rev n :=
    (falls _ (valid n).1 (by linarith [(valid n).2])).2
  have anti : Antitone rev := antitone_nat_of_succ_le (fun n => (dec n).le)
  let t (j : ℕ) := rev (K-j)
  let a (j : ℕ) := q (t (j+1))/2
  refine ⟨t,a,fun j => valid _,fun i j h => anti (Nat.sub_le_sub_left h K),?_⟩
  intro j hj
  have revIndex : K-j = (K-(j+1))+1 := by omega
  have prev : t j = f (t (j+1)) := by unfold t; rw [revIndex]
  have opt := facts _ (valid (K-(j+1))).1 (by linarith [(valid (K-(j+1))).2])
  change 0 < q (t (j+1)) ∧ q (t (j+1)) ≤ t (j+1)/8 ∧
    q (t (j+1)) ≤ ε (scaleCoefficient (t (j+1))) (scaleLength (t (j+1))) ∧
    q (t (j+1)) ≤ 1/100 at opt
  obtain ⟨h₀,h₁,h₂,h₃⟩ := opt
  dsimp [a]
  refine ⟨?_, by positivity, ?_, by linarith, by linarith, by linarith⟩
  · unfold t
    rw [revIndex]
    exact dec _
  · rw [prev]
    dsimp [f]
    ring


/-- A stopping stage uses `δ = 8*t(j+1)` and removes at most `a(j)*N/2`
vertices. The next cut scale determines the walk length and its coefficient. -/
theorem wide_walk_scales (M : ℕ) (mp : 0 < M) (ξ : ℝ → ℝ → ℕ → ℝ) {c : ℝ} (cp : 0 < c)
    (pos : ∀ b ρ L, 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → 3 ≤ L → Odd L → 0 < ξ b ρ L) :
    ∃ (t a : ℕ → ℝ) (s : Fin (20*M) → WalkScale),
      (∀ j, 0 < t j ∧ t j < 1/1000000) ∧ (∀ j, t j * (M:ℝ)^2 ≤ 1/1000000) ∧
      ∀ j : Fin (20*M), let p := s j
        0 < a j ∧ 324*t j = a j ^ 2 ∧ 8*a j < t (j.val+1) ∧
        a j < ξ p.b p.ρ p.length ∧ a j < c/100 ∧ a j < p.ρ ∧
        a j < 1/100 ∧ 128*p.ρ*M ≤ 1 ∧ 128/(8*t (j.val+1)) < (p.height : ℝ) := by
  let p (L : ℕ) : WalkScale := ⟨128*(M+L+1),by omega⟩
  let tol (_ : ℝ) (L : ℕ) := min (ξ (p L).b (p L).ρ (p L).length) (min (c/100) (p L).ρ)
  have tolPos (b L) (_hb : 0 < b) (_hb' : b ≤ 1) (_hL : 3 ≤ L) (_odd : Odd L) :
      0 < tol b L := by
    obtain ⟨b₁,b₂,r₁,r₂,l,o⟩ := (p L).acceptable
    exact lt_min (pos _ _ _ b₁ b₂ r₁ r₂ l o) (lt_min (by positivity) r₁)
  have mr : (1:ℝ) ≤ M := by exact_mod_cast mp
  let z₀ : ℝ := (1/1000000)/(M:ℝ)^2
  have sp : 0 < (M:ℝ)^2 := by positivity
  have zs : z₀ ≤ 1/1000000 := by
    apply (div_le_iff₀ sp).mpr
    nlinarith
  obtain ⟨t,a,vt,_,stages⟩ := wide_scales (20*M) (show 0 < z₀ by unfold z₀; positivity) zs tol tolPos
  have valid (j : ℕ) := And.intro (vt j).1 ((vt j).2.trans_le zs)
  have tiny (j : ℕ) := (lt_div_iff₀ sp).mp (show t j < (1/1000000)/(M:ℝ)^2 from (vt j).2)
  refine ⟨t,a,fun j => p (scaleLength (t (j.val+1))),valid,fun j => (tiny j).le,?_⟩
  intro j
  let z := t (j.val+1)
  let L := scaleLength z
  have zp : 0 < z := (valid _).1
  obtain ⟨_,ap,sq,gap,eps,small⟩ := stages j j.isLt
  have parts : a j < ξ (p L).b (p L).ρ (p L).length ∧ a j < c/100 ∧ a j < (p L).ρ := by
    simpa [tol, lt_min_iff, z, L] using eps
  refine ⟨ap,sq,gap,parts.1,parts.2.1,parts.2.2,small,?_,?_⟩
  · change 128*(p L).ρ*M ≤ 1
    rw [mul_right_comm, ← (p L).height_rho]
    apply mul_le_mul_of_nonneg_right _ (p L).rho_pos.le
    change 128*(M:ℝ) ≤ ((128*(M+L+1):ℕ):ℝ)
    push_cast
    linarith [Nat.cast_nonneg L (α := ℝ)]
  have low : 4/z + 5 ≤ (L : ℝ) := (scaleLength_spec z).2.2
  have ratio : 128/(8*z) = 4*(4/z) := by ring
  change 128/(8*z) < ((128*(M+L+1):ℕ):ℝ)
  rw [ratio]
  push_cast
  linarith [Nat.cast_nonneg L (α := ℝ)]

end Overfull.V64.WidePartition
