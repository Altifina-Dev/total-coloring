import MultiAssemble.Estimates

/-! The tested parts use a common length-three walk estimate.
At any further type there are finitely many possible walk lengths.
Choose one allowance for all of them before choosing the host graph. -/

namespace MultiTotal.FixedColor

open Finset
noncomputable section

variable {μ : ℕ} {t : ℝ}

def listBase (mp : 4 ≤ μ) (tp : 0 < t) : CoreScale :=
  ⟨μ,t^2,3,by omega,by positivity,by decide,le_rfl⟩

def listScale (mp : 4 ≤ μ) (j L : ℕ) (hj : 3 ≤ j) (odd : Odd L) (hl : 3 ≤ L) :
    CoreScale :=
  ⟨μ,1/(j:ℝ),L,by omega,by
    have : 0 < j := by omega
    positivity,odd,hl⟩

def lengthScale (mp : 4 ≤ μ) (tp : 0 < t) (j L : ℕ) : CoreScale :=
  if h : 3 ≤ j ∧ Odd L ∧ 3 ≤ L then listScale mp j L h.1 h.2.1 h.2.2 else listBase mp tp

structure Choices (μ : ℕ) (t a : ℝ) (q : ℕ → ℝ) : Prop where
  mult : 4 ≤ μ
  tp : 0 < t
  small : t ≤ 1/40
  positive : 0 < a
  first : a ≤ t*(listBase mult tp).tolerance theorem_2_4
  pos : ∀ i, 0 < q i
  fee : ∀ i, q i ≤ t/10
  later : ∀ j L, L ≤ j → q j ≤ t*(lengthScale mult tp j L).tolerance theorem_2_4

theorem choices (mp : 4 ≤ μ) (tp : 0 < t) (tl : t ≤ 1/40) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ q : ℕ → ℝ, (∀ i, 0 < q i) ∧ (∀ i, q i ≤ t/10) ∧
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Choices μ t a q := by
  have choose (j : ℕ) : ∃ u : ℝ, 0 < u ∧ u ≤ t/10 ∧
      ∀ L ≤ j, u ≤ t*(lengthScale mp tp j L).tolerance theorem_2_4 := by
    obtain ⟨k,_,least⟩ := exists_min_image (range (j+1))
      (fun L => (lengthScale mp tp j L).tolerance theorem_2_4) (⟨0,by simp⟩)
    let v := (lengthScale mp tp j k).tolerance theorem_2_4
    have vp : 0 < v := (lengthScale mp tp j k).tolerance_pos _
    refine ⟨min (t/10) (t*v),by positivity,min_le_left _ _,fun L hl => ?_⟩
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (least L (mem_range.mpr (by omega))) tp.le)
  choose q qp qs tol using choose
  exact ⟨_,mul_pos tp ((listBase mp tp).tolerance_pos theorem_2_4),q,qp,qs,
    fun _ ap h => ⟨mp,tp,tl,ap,h,qp,qs,tol⟩⟩

structure Large (μ N J D : ℕ) (t a w : ℝ) (q : ℕ → ℝ) : Prop where
  mult : 4 ≤ μ
  tp : 0 < t
  room : 4 ≤ a*D
  initial : ((listBase mult tp).minOrder theorem_2_4:ℝ) ≤ 8*t*D
  order : ∀ j ≤ J, ∀ L ≤ j, ((lengthScale mult tp j L).minOrder theorem_2_4:ℝ) ≤ 8*t*D
  cost : ∀ j ≤ J, 4*(Typed.limit N (w^2)+2) ≤ q j*D

variable {a : ℝ} {q : ℕ → ℝ}

theorem Choices.eventually (ch : Choices μ t a q) (N J : ℕ) (w : ℝ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, Large μ N J D t a w q := by
  let threshold (r : CoreScale) := ⌈(r.minOrder theorem_2_4:ℝ)/(8*t)⌉₊
  let M (j : ℕ) := (range (j+1)).sup (fun L => threshold (lengthScale ch.mult ch.tp j L))
  let F (j : ℕ) := max (M j) ⌈4*(Typed.limit N (w^2)+2)/q j⌉₊
  let B := max ⌈4/a⌉₊ (threshold (listBase ch.mult ch.tp))
  refine ⟨max B ((range (J+1)).sup F),fun D hd => ?_⟩
  obtain ⟨left,right⟩ := max_le_iff.mp hd
  have h (j : ℕ) (hj : j ≤ J) : F j ≤ D :=
    (le_sup (f := F) (mem_range.mpr (show j < J+1 by omega))).trans right
  have tp := ch.tp
  have ord (r : CoreScale) (hr : threshold r ≤ D) : (r.minOrder theorem_2_4:ℝ) ≤ 8*t*D :=
    (div_le_iff₀' (by positivity : 0 < 8*t)).mp (Nat.le_of_ceil_le hr)
  obtain ⟨price,low⟩ := max_le_iff.mp left
  refine ⟨ch.mult,ch.tp,(div_le_iff₀' ch.positive).mp (Nat.le_of_ceil_le price),ord _ low,?_,?_⟩
  · intro j hj L hl
    have le : threshold (lengthScale ch.mult ch.tp j L) ≤ M j :=
      le_sup (f := fun l => threshold (lengthScale ch.mult ch.tp j l))
        (mem_range.mpr (show L < j+1 by omega))
    exact ord _ (le.trans (max_le_iff.mp (h j hj)).1)
  · intro j hj
    exact (div_le_iff₀' (ch.pos j)).mp (Nat.le_of_ceil_le (max_le_iff.mp (h j hj)).2)

end
end MultiTotal.FixedColor
