import MultiWalk.EdgeCut

/-! Proposition 14.7, Step 2. Once the cores and high vertices have
been rounded, the comparison needs only the two aggregate estimates
on that set. It uses no degree estimate on individual vertices of
the expanded grouped cores. -/

namespace MultiTotal.Shortcut

open Finset Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The window and the geometric hypotheses on the restored graph.
H consists of actual names, Z of ordinary virtual names, K of the
restored names and R of actual reserve names. O is the ordinary
padding region and C indexes whole cores. -/
structure Transfer (G : Graph V E) (H Z K R : Finset E) (S O : Finset V)
    (C : I → Finset V) (Q : Matrix V V ℝ)
    (d μ : ℕ) (N k β α γ u : ℝ) : Prop where
  dp : 0 < (d:ℝ)
  mp : 0 < μ
  np : 1 ≤ N
  bp : 0 < β
  ap : 0 < α
  gp : 0 < γ
  param : 1000*(μ:ℝ)*β = k*α
  tiny : 82*(μ:ℝ)*β ≤ k/4
  base : γ*d/5 ≤ u
  scale : 45*N*(d:ℝ)^((7:ℝ)/4)/γ ≤ (μ:ℝ)*β*d^2
  step : ∀ x y, actual G R u x y ≤ Q x y
  degree : ∀ x ∈ O, (G.star H x).card ≤ d
  virtual : Z ⊆ H
  padding : ∀ x ∈ O, 0.9*(d:ℝ) ≤ (G.star Z x).card
  thin : ∀ T : Finset V, (T.card:ℝ) ≤ N*d →
    2*Factor.count G Z T ≤ 0.05*(d:ℝ)*(T ∩ O).card
  away : ∀ i, Disjoint (C i) O
  restored : ∀ e ∈ K \ H, (G.a e ∈ O ∧ G.b e ∈ O) ∨ ∃ i, G.a e ∈ C i ∧ G.b e ∈ C i
  reg : ∀ x ∉ O, (G.star K x).card = d
  density : ∀ T, Disjoint T O → (T.card:ℝ) ≤ N*d →
    (∀ i, C i ⊆ T ∨ Disjoint (C i) T) → k/4*d ≤ ((T ∩ S).card:ℝ) →
    2*Factor.count G K T ≤ (1-α)*d*T.card

variable {G : Graph V E} {H Z K R : Finset E} {S O : Finset V} {C : I → Finset V}
    {Q : Matrix V V ℝ} {d μ : ℕ} {N k β α γ u : ℝ}

private theorem normalize {D a m b c : ℝ}
    (dp : 0 < D) (np : 1 ≤ N) (gp : 0 < γ) (base : γ*D/5 ≤ u) (an : 0 ≤ a)
    (scale : 45*N*a/γ ≤ m*D^2) (low : c/u < 68*m*D)
    (charge : (u/D)*b ≤ c + 8*N*a + a) : b < 69*m*D^2 := by
  have up : 0 < u := lt_of_lt_of_le (by positivity) base
  have nn : 0 ≤ N := by linarith only [np]
  have pay : 9*N*a ≤ (u/D)*(m*D^2) := by
    have budget := mul_le_mul_of_nonneg_left scale (by positivity : 0 ≤ u/D)
    refine le_trans ?_ budget
    have ratio : γ/5 ≤ u/D := (le_div_iff₀ dp).mpr (by linarith only [base])
    have cost := mul_le_mul_of_nonneg_right ratio (by positivity : 0 ≤ 45*N*a/γ)
    refine le_trans (le_of_eq ?_) cost
    field_simp
    ring
  have scaled := (div_lt_iff₀ up).mp low
  have exactScale : (u/D)*D^2 = u*D := by field_simp
  have eq := congrArg (· * m) exactScale
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ u/D)
  linarith only [charge,pay,eq,scaled,mul_le_mul_of_nonneg_right np an]

theorem Transfer.actual_bound (h : Transfer G H Z K R S O C Q d μ N k β α γ u)
    (Y : Finset V) (small : cut Q Y < 68*(μ:ℝ)*β*d)
    (close : |Factor.count G R Y - u/d * Factor.count G H Y| ≤ 4*N*(d:ℝ)^((7:ℝ)/4))
    (total : |(∑ x ∈ Y, ((G.star R x).card:ℝ)) -
      u/d * (∑ x ∈ Y, ((G.star H x).card:ℝ))| ≤ (d:ℝ)^((7:ℝ)/4)) :
    ((H ∩ G.boundary Y).card:ℝ) < 69*(μ:ℝ)*β*d^2 := by
  have cmp : ((R ∩ G.boundary Y).card:ℝ) / u ≤ cut Q Y := by
    rw [← actual_cut]
    unfold cut
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => h.step x y
  rw [degree_sum,degree_sum] at total
  have charge : u/d * ((H ∩ G.boundary Y).card:ℝ) ≤ ((R ∩ G.boundary Y).card:ℝ) +
      8*N*(d:ℝ)^((7:ℝ)/4) + (d:ℝ)^((7:ℝ)/4) := by
    linarith only [(abs_le.mp close).2,(abs_le.mp total).1]
  rw [mul_assoc (69:ℝ) (μ:ℝ) β]
  rw [mul_assoc (68:ℝ) (μ:ℝ) β] at small
  exact normalize h.dp h.np h.gp h.base (by positivity) h.scale (cmp.trans_lt small) charge

theorem Transfer.no_small (h : Transfer G H Z K R S O C Q d μ N k β α γ u)
    (Y : Finset V) (size : (Y.card:ℝ) ≤ N*d)
    (whole : ∀ i, C i ⊆ Y ∨ Disjoint (C i) Y)
    (many : k/2*d ≤ ((Y ∩ S).card:ℝ)) (small : cut Q Y < 68*(μ:ℝ)*β*d)
    (close : |Factor.count G R Y - u/d * Factor.count G H Y| ≤ 4*N*(d:ℝ)^((7:ℝ)/4))
    (total : |(∑ x ∈ Y, ((G.star R x).card:ℝ)) -
      u/d * (∑ x ∈ Y, ((G.star H x).card:ℝ))| ≤ (d:ℝ)^((7:ℝ)/4)) : False := by
  have low := h.actual_bound Y small close total
  have dp := h.dp
  have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr h.mp
  have bp := h.bp
  have pos : 0 < (μ:ℝ)*β*d^2 := by positivity
  have few : ((Y ∩ O).card:ℝ) < 82*(μ:ℝ)*β*d := by
    apply lt_of_mul_lt_mul_left _ dp.le
    have price := padding_cut G H Z Y O h.virtual h.padding (h.thin Y size)
    linarith only [price,low,pos]
  let X := Y \ (Y ∩ O)
  have sub : X ⊆ Y := sdiff_subset
  have clean : Disjoint X O := by
    refine disjoint_left.mpr fun x hx ho => ?_
    obtain ⟨hy,ne⟩ := mem_sdiff.mp hx
    exact ne (mem_inter.mpr ⟨hy,ho⟩)
  have blocks (i) : C i ⊆ X ∨ Disjoint (C i) X := by
    rcases whole i with yes | no
    · exact .inl fun x hx => mem_sdiff.mpr ⟨yes hx,fun both =>
        disjoint_left.mp (h.away i) hx (mem_inter.mp both).2⟩
    exact .inr (no.mono_right sub)
  have live : k/4*d ≤ ((X ∩ S).card:ℝ) := by
    have remain : Y ∩ S ⊆ (X ∩ S) ∪ (Y ∩ O) := by
      intro x hx
      by_cases ho : x ∈ Y ∩ O
      · exact mem_union_right _ ho
      obtain ⟨hy,hs⟩ := mem_inter.mp hx
      exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hy,ho⟩,hs⟩)
    have bd : ((Y ∩ S).card:ℝ) ≤ ((X ∩ S).card:ℝ) + (Y ∩ O).card := by
      exact_mod_cast (card_le_card remain).trans (card_union_le _ _)
    linarith only [bd,many,few,mul_le_mul_of_nonneg_right h.tiny dp.le]
  have gap := h.density X clean ((Nat.cast_le.mpr (card_le_card sub)).trans size) blocks live
  have cutX := density_cut G H K O X C h.restored clean blocks (fun x hx => by
    rw [h.reg x hx]) gap
  have cost : ((H ∩ G.boundary X).card:ℝ) ≤
      ((H ∩ G.boundary Y).card:ℝ) + (d:ℝ)*(Y ∩ O).card := by
    exact_mod_cast shed G H Y (Y ∩ O) inter_subset_left (fun x hx => h.degree x (mem_inter.mp hx).2)
  have bound : α*d*X.card < 151*(μ:ℝ)*β*d^2 := by
    linarith only [cutX,cost,low,mul_lt_mul_of_pos_left few dp]
  have large : k/4*d ≤ (X.card:ℝ) :=
    live.trans (Nat.cast_le.mpr (card_le_card inter_subset_left))
  have floor := mul_le_mul_of_nonneg_left large (mul_pos h.ap dp).le
  have eq := congrArg (· * (d:ℝ)^2) h.param
  linarith only [bound,floor,eq,pos]

end
end MultiTotal.Shortcut
