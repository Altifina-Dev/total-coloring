import MultiComparison.Numeric
import MultiComparison.Threshold
import MultiComparison.Budget
import MultiRounding.Pick

/-! A common threshold for the initial matching and all temporary
factors. The incidence exponent is fixed before the graph. -/

namespace MultiTotal.Division.Frame

open Distribution Distribution.Layer Rounding
noncomputable section

structure StageScale (p u μ N j D l : ℕ) (g b η θ z β : ℝ) : Prop where
  width : Width p j D l z N
  pick : PickAt D u μ N
  ok : ∀ {V E J C : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {P : Plan G J p} (T : Frame P C), T.D = D → T.μ = μ → T.g = g →
      T.Values N j b η β → T.Bounds b η θ z ∧
        ∀ k : ℕ, (Real.log T.D)^5 ≤ k → (T.budget T.A k).Fits

theorem Parameters.scale {μ N j : ℕ} {g b η θ z β γ : ℝ}
    (s : Parameters μ N j g b η θ z β γ) (p u : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ l, StageScale p u μ N j D l g b η θ z β := by
  obtain ⟨A,basic⟩ := basic_threshold s.mp s.np s.gp s.room s.cap s.bags
  obtain ⟨B,wide⟩ := widths p j s.zp (s.zn.trans (by norm_num)) (Nat.cast_pos.mpr s.np)
  obtain ⟨C,pick⟩ := Rounding.pick u μ N s.mp s.np
  have bp : 0 < β := by linarith only [s.gp,s.gap]
  have mp := s.mp
  have wp : 0 < (0.001:ℝ)*β/μ := by positivity
  have en := s.en
  obtain ⟨D₁,fit⟩ := budget_threshold (j := j) (cc := 13*(j:ℝ)*μ*η)
    s.mp s.np (mul_nonneg (Nat.cast_nonneg _) s.bn) wp (by positivity)
    (by positivity : 0 ≤ 11*(j:ℝ)*μ*η) s.tiny
  refine ⟨max (max A B) (max C D₁),?_⟩
  intro D hd
  obtain ⟨ab,cd⟩ := max_le_iff.mp hd
  obtain ⟨aa,bb⟩ := max_le_iff.mp ab
  obtain ⟨cc,dd⟩ := max_le_iff.mp cd
  obtain ⟨l,h⟩ := wide D bb
  refine ⟨l,h,pick D cc,?_⟩
  intro V E J K _ _ _ G P T de me ge v
  constructor
  · obtain ⟨dp,nn,room,loss,quant,tiny,large,small,rep,rate,trim,start⟩ := basic D aa
    constructor <;> simp only [v.error,v.size,de,me,ge] <;> assumption
  · subst D
    apply fit T.D dd T rfl me v.size v.signed v.error v.links
    · simpa only [me] using v.high
    · simpa only [me] using v.cap
    · simpa only [me] using v.wide
    · simpa only [me] using v.close

end
end MultiTotal.Division.Frame
