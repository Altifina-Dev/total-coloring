import MultiType.Scale

/-! Scale choices with type tolerances chosen before extraction. -/

namespace MultiTotal.Typed

variable {b ρ : ℝ}

theorem coefficients (N : ℕ) (bp : 0 < b) (rp : 0 < ρ)
    (q : ℕ → ℝ) (qp : ∀ i, 3 ≤ i → 0 < q i) (qs : ∀ i, 3 ≤ i → q i ≤ 1/10) :
    ∃ a : ℕ → ℝ, ∀ i, 3 ≤ i → Small N (a i) (q i) b ρ := by
  have gp : 0 < (cap N:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
    (lt_of_lt_of_le (by decide : 0 < 7) Slots.charge_large) (by omega))
  have sp : 0 < saving ((N:ℝ)+2) b := by unfold saving; positivity
  have choice (i : ℕ) (hi : 3 ≤ i) : ∃ a : ℝ, Small N a (q i) b ρ := by
    have pos := qp i hi
    let x := q i/100/((N:ℝ)+3)
    let y := saving ((N:ℝ)+2) b/4
    let z := ρ/(2000*((N:ℝ)+3))
    let u := ρ/(2400*((N:ℝ)+2)^2*(cap N:ℝ))
    let v := (1:ℝ)/1000/(cap N:ℝ)
    let w := (1:ℝ)/10000/((N:ℝ)+5)
    let r := min x (min y (min z (min u (min v w))))
    have p : 0 < r := by unfold r x y z u v w; positivity
    obtain ⟨a,ap,ar⟩ := exists_between p
    have h := ar
    simp only [r,lt_min_iff] at h
    obtain ⟨hx,hy,hz,hu,hv,hw⟩ := h
    exact ⟨a,ap,(lt_div_iff₀' (by positivity)).mp hx,qs i hi,
      ((lt_div_iff₀' (by norm_num : (0:ℝ)<4)).mp hy).le,
      ((lt_div_iff₀' (by positivity)).mp hz).le,((lt_div_iff₀' (by positivity)).mp hu).le,
      ((lt_div_iff₀' gp).mp hv).le,((lt_div_iff₀' (by positivity)).mp hw).le⟩
  choose! a ok using choice
  exact ⟨a,ok⟩

theorem size_eventually (N : ℕ) (bp : 0 < b) (bs : b ≤ 1/100)
    (rp : 0 < ρ) (rs : ρ ≤ 1/100) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, Size N d b ρ := by
  let t := saving ((N:ℝ)+2) b
  have tp : 0 < t := by unfold t saving; positivity
  let M := max (100/ρ) (max (20/t) (max (((N:ℝ)+2)/(t/150)^3) (100*limit N b)))
  refine ⟨max 1000 ⌈M⌉₊,fun d hd => ?_⟩
  obtain ⟨big,high⟩ := max_le_iff.mp hd
  have h : M ≤ (d:ℝ) := Nat.le_of_ceil_le high
  simp only [M,max_le_iff] at h
  obtain ⟨width,gain,grow,tail⟩ := h
  exact ⟨bp,bs,rp,rs,big,(div_le_iff₀ rp).mp width,(div_le_iff₀' tp).mp gain,
    (div_le_iff₀' (by positivity)).mp grow,by linarith only [tail]⟩

end MultiTotal.Typed
