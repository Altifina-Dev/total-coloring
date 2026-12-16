import MultiExpand.Shores
import MultiGroupBalance.Theorem

/-! Restore the parity and discrepancy bounds of Lemma 14.6
on ordinary and bipartite cores, allowing unused representatives. -/

namespace MultiTotal.Expand

open Finset Graph GroupBalance Walk
open scoped Classical
noncomputable section

variable {V E W F I Z : Type}
    {G : Graph V E} {H : Graph W F} {S : Finset V} {f : V → W} {r : ℕ}
    {K : Finset F} {j : ↥K ↪ E} {R : Finset E}
    {γ η b : ℝ} {d : ℕ} {Y Y' : H.Painting (Fin r)} {P : PairedParts W}
    {A B : Finset V} {U : Finset W} {D : Graph W Z}
    {sides : Finset (Finset W)} {w : W → W → ℝ} {grouped : Bool}

def Ordinary (H : Graph W F) (f : V → W) (K : Finset F) (Y : H.Painting (Fin r))
    (A : Finset V) (b : ℝ) (d : ℕ) : Prop :=
  ∃ L : Finset W, (∀ x, x ∈ A ↔ f x ∈ L) ∧ L.card % 2 = A.card % 2 ∧
    (∀ e ∉ K, H.a e ∈ L ↔ H.b e ∈ L) ∧
    (∑ x ∈ L, (Y.freeCount x:ℝ)) ≤ 1.4*A.card ∧ (L.card:ℝ) ≤ b*d

variable [DecidableEq W]

def Bipartite (H : Graph W F) (f : V → W) (K : Finset F) (Y : H.Painting (Fin r))
    (P : PairedParts W) (A B : Finset V) (grouped : Bool) (γ η b : ℝ) (d : ℕ) : Prop :=
  ∃ L R : Finset W, (∀ x, x ∈ A ↔ f x ∈ L) ∧ (∀ x, x ∈ B ↔ f x ∈ R) ∧
    A.card + R.card = L.card + B.card ∧ L ∈ P.parts ∧ P.mate L = R ∧
    Across H L R K ∧ Disjoint L R ∧
    if grouped then
      |∑ c, signed Y L R K c| ≤ 5*b*d ∧
      (∑ x ∈ L, (Y.freeCount x:ℝ)) + (∑ x ∈ R, (Y.freeCount x:ℝ)) ≤ 2.9*width A B ∧
      (L.card:ℝ) ≤ b*d ∧ (R.card:ℝ) ≤ b*d
    else
      |∑ c, score Y L R c| ≤ 4*η*d/γ + 4*(d:ℝ)^((4:ℝ)/5) ∧
      R ∈ P.parts ∧ (∑ c, (Y.coverage L c:ℝ)) ≤ η*(d:ℝ)^2 ∧
      (∑ c, (Y.coverage R c:ℝ)) ≤ η*(d:ℝ)^2

variable [Fintype W] [Fintype Z] [DecidableEq E] (names : Names G H f K j)
    (good : Balanced D U sides Y P w d γ η b Y')

include names good

theorem single_bounds (ord : Ordinary H f K Y A b d) :
    Shortcut.wrong G (classes K j Y') A ≤ 1.4*width A ∅ ∧
    ∀ c, hits G (classes K j Y' c) A ≤ b*d := by
  obtain ⟨L,eq,mod,aux,miss,cap⟩ := ord
  rw [names.wrong Y' A L eq]
  refine ⟨(good.single L K A.card mod aux miss).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)),?_⟩
  intro c
  rw [names.hits Y' A L eq]
  exact (Nat.cast_le.mpr (good.size L K c)).trans cap

theorem pair_bounds [Fintype F] (pair : Bipartite H f K Y P A B grouped γ η b d)
    (gain : 4*η*d/γ + 4*(d:ℝ)^((4:ℝ)/5) ≤ 5*b*d)
    (cap : 2+η*(d:ℝ)^2/r ≤ b*d) :
    (∀ c, |discrepancy G (classes K j Y' c) A B| ≤ 2) ∧
    (∑ c, |discrepancy G (classes K j Y' c) A B|) ≤ Shortcut.coreBound grouped r (width A B) ∧
    |∑ c, discrepancy G (classes K j Y' c) A B| ≤ 5*b*d ∧
    (∀ c, hits G (classes K j Y' c) A ≤ b*d) ∧
    ∀ c, hits G (classes K j Y' c) B ≤ b*d := by
  obtain ⟨L,R,left,right,offset,mem,mate,cross,sep,prem⟩ := pair
  simp_rw [names.discrepancy Y' A B L R left right offset,names.hits Y' A L left,
    names.hits Y' B R right]
  cases grouped
  · simp at prem
    obtain ⟨sign,rm,one,two⟩ := prem
    obtain ⟨i,t,a⟩ := good.ungrouped L mem R mate sign
    simp_rw [signed_eq Y' L R K cross sep]
    refine ⟨i,t,a.trans gain,?_,?_⟩
    · intro c
      exact (Nat.cast_le.mpr (count_le Y' L K c)).trans ((good.boundary L mem η one c).trans cap)
    · intro c
      exact (Nat.cast_le.mpr (count_le Y' R K c)).trans ((good.boundary R rm η two c).trans cap)
  · simp at prem
    obtain ⟨sign,miss,one,two⟩ := prem
    have eq : ((max A.card B.card : ℕ):ℝ) = width A B := by rw [Nat.cast_max,width]
    rw [← eq] at miss
    obtain ⟨i,t,a⟩ := good.pair L mem R mate K cross sep _ sign miss
    rw [eq] at t
    exact ⟨i,t.trans (min_le_right _ _),a,
      fun c => (Nat.cast_le.mpr (good.size L K c)).trans one,
      fun c => (Nat.cast_le.mpr (good.size R K c)).trans two⟩

end
end MultiTotal.Expand
