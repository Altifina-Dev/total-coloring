import MultiEntry.Scale
import MultiTransition.Scale
import MultiRestore.Scale
import MultiSwitch.Pads

/-! A common degree threshold for the entry and all full stages.
The width is chosen using the full family of tests. Its lower
product bound also controls the cost of restoring the degrees. -/

namespace MultiTotal.Iteration

open Filter Division Division.Frame

structure Scales (p a μ N j d l : ℕ) (g b η θ z β : ℝ) : Prop where
  big : 2 ≤ d
  wide : 2002*N ≤ d
  pd : p ≤ d
  jd : j ≤ d
  stage : StageScale p (a+4+2) μ N j d l g b η θ z β
  first : Entry.FirstScale p μ j d b η θ z ((d:ℝ)^(-(1:ℝ)/8)/z)
  limits : Transition.Limits p j N μ d b z (20*z) η
  restore : ∀ k : ℕ, 10*z*d ≤ (k:ℝ) → Restore.Scale d N (2^l) μ k (a+4) (20*z)
  switch : Switch.Bounds N d (2^l) μ (20*z)
  qd : 2^l ≤ d

theorem threshold (p a : ℕ) {μ N j : ℕ} {g b η θ z β γ : ℝ}
    (s : Parameters μ N j g b η θ z β γ) (tp : 0 < θ) (small : z ≤ 1/20)
    (room : Entry.allowanceLimit μ η θ < 2*b/3) (bp : 0 < b)
    (drift : Transition.drift μ N η (20*z) ≤ b/6) (many : 8 ≤ N)
    (area : 8 ≤ (N:ℝ)*(20*z)) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ l, Scales p a μ N j d l g b η θ z β := by
  have pos : 0 < 20*z := mul_pos (by norm_num) s.zp
  have low : 20*z ≤ 1 := by linarith only [small]
  obtain ⟨A,entry⟩ := Entry.entry_scale p s tp small room
  obtain ⟨B,stage⟩ := s.scale p (a+4+2)
  obtain ⟨C,limits⟩ := Transition.limits p j N μ s.np s.mp bp s.zp pos low s.en drift
  obtain ⟨R,restore⟩ := Restore.scalar_threshold N μ (a+4) s.np pos
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B,eventually_ge_atTop C,
    eventually_ge_atTop R,eventually_ge_atTop 2,eventually_ge_atTop (2002*N),
    eventually_ge_atTop p,eventually_ge_atTop j,eventually_ge_atTop ⌈Real.exp 1⌉₊]
    with d ha hb hc hr big wide pd jd lg
  obtain ⟨l,sc⟩ := stage d hb
  have ed : Real.exp 1 ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr lg)
  have dp := (Real.exp_pos _).trans_le ed
  have one : 1 ≤ Real.log d := Real.exp_le_exp.mp (by rwa [Real.exp_log dp])
  have size : (1:ℝ) ≤ stageCount d := (one_le_pow₀ one (n := 6)).trans (Nat.le_ceil _)
  have qd : 2^l ≤ d :=
    (Nat.le_mul_of_pos_right _ (by exact_mod_cast size : 1 ≤ stageCount d)).trans sc.width.lower
  have ok := restore d hr (2^l) sc.width.lower qd
  have start : 20*z*d/2 ≤ (d:ℝ) := by
    linarith only [mul_le_of_le_one_left dp.le low,dp]
  refine ⟨l,big,wide,pd,jd,sc,(entry d ha).2.1,limits d hc,?_,?_,qd⟩
  · intro k hk
    exact (ok k (by linarith only [hk])).1
  · exact ⟨by omega,many,qd,pos,low,area,one,(ok d start).2⟩

end MultiTotal.Iteration
