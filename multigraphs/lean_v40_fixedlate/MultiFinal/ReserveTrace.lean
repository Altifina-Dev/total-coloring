import MultiFinal.Reserve

/-!
# Transferring Proposition 14.3 to the final graph

Only regular vertices and surviving reserve names have to map back
to the host. A surviving edge can have a new endpoint outside the
regular vertices. For internal edges both ends are still regular,
so injectivity transfers the induced edge bound with no rounding loss.
-/

namespace MultiTotal.FinalStep

open Finset MultiTotal.Odd
open scoped Classical

variable {V E Z F : Type}

structure ReserveTrace (G : Graph V E) (W : Finset V) (R : Finset E)
    (H : Graph Z F) (A : Finset Z) (S : Finset F) where
  vertex : ↥W ↪ Z
  edge : ↥R ↪ F
  regular : ∀ x, vertex x ∈ A
  reserved : ∀ e, edge e ∈ S
  incidence : ∀ e x, G.Inc x.val e.val → H.Inc (vertex x) (edge e)

private theorem both {H : Graph Z F} {T : Finset Z} {u v : Z} {e : F}
    (ne : u ≠ v) (hu : u ∈ T) (hv : v ∈ T) (eu : H.Inc u e) (ev : H.Inc v e) :
    H.a e ∈ T ∧ H.b e ∈ T := by
  rcases eu with a | b <;> rcases ev with c | d
  · exact (ne (a.symm.trans c)).elim
  · exact ⟨a.symm ▸ hu,d.symm ▸ hv⟩
  · exact ⟨c.symm ▸ hv,b.symm ▸ hu⟩
  · exact (ne (b.symm.trans d)).elim

variable [Fintype E] [Fintype F] {G : Graph V E} {W : Finset V} {R : Finset E}
    {H : Graph Z F} {A : Finset Z} {S : Finset F} {p D μ n₀ : ℕ} {d₀ β : ℝ}

theorem ReserveTrace.inside (h : ReserveTrace G W R H A S) (Y : Finset V) (sub : Y ⊆ W) :
    ∃ T ⊆ A, T.card = Y.card ∧ (G.inside Y ∩ R).card ≤ (H.inside T ∩ S).card := by
  let j : ↥Y ↪ Z := {
    toFun := fun x => h.vertex ⟨x.val,sub x.property⟩
    inj' := fun _ _ eq => Subtype.ext (congrArg (fun z : ↥W => z.val) (h.vertex.injective eq)) }
  let T := univ.map j
  refine ⟨T,?_,by simp [T],?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    exact h.regular ⟨x.val,sub x.property⟩
  let k (e : ↥(G.inside Y ∩ R)) : ↥R := ⟨e.val,(mem_inter.mp e.property).2⟩
  have mark (e : ↥(G.inside Y ∩ R)) : h.edge (k e) ∈ H.inside T ∩ S := by
    obtain ⟨a,b⟩ := (mem_filter.mp (mem_inter.mp e.property).1).2
    let x : ↥W := ⟨G.a e.val,sub a⟩
    let y : ↥W := ⟨G.b e.val,sub b⟩
    have ne : h.vertex x ≠ h.vertex y := fun eq =>
      G.ne e.val (congrArg (fun z : ↥W => z.val) (h.vertex.injective eq))
    have hx : h.vertex x ∈ T := mem_map.mpr ⟨⟨_,a⟩,mem_univ _,rfl⟩
    have hy : h.vertex y ∈ T := mem_map.mpr ⟨⟨_,b⟩,mem_univ _,rfl⟩
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h.reserved _⟩
    exact both ne hx hy (h.incidence (k e) x (.inl rfl)) (h.incidence (k e) y (.inr rfl))
  apply card_le_card_of_injective (f := fun e => ⟨h.edge (k e),mark e⟩)
  intro e f eq
  have same : h.edge (k e) = h.edge (k f) := congrArg Subtype.val eq
  exact Subtype.ext (congrArg (fun t : ↥R => t.val) (h.edge.injective same))

theorem ReserveTrace.gap (h : ReserveTrace G W R H A S) (size : p ≤ n₀)
    (split : ∀ T ⊆ A, T.card ≤ n₀ →
      2*((H.inside T ∩ S).card : ℝ) ≤ (1-β/8)*d₀*T.card)
    (Y : Finset V) (sub : Y ⊆ W) (few : Y.card < p) :
    2*((G.inside Y ∩ R).card : ℝ) ≤ (1-β/8)*d₀*Y.card := by
  obtain ⟨T,reg,card,le⟩ := h.inside Y sub
  have up := split T reg (card.le.trans (few.le.trans size))
  rw [card] at up
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num : (0:ℝ) ≤ 2)).trans up

/-- The initial reserve allows degree one below the nominal degree.
The exact induced edge bound absorbs this loss within the two units
provided for rounding in the final estimate. -/
theorem reserve_from_split (G : Graph V E) (p : ℕ) (W : Finset V) (R : Finset E)
    (h : ReserveTrace G W R H A S) (size : p ≤ n₀)
    (split : ∀ T ⊆ A, T.card ≤ n₀ →
      2*((H.inside T ∩ S).card : ℝ) ≤ (1-β/8)*d₀*T.card)
    (degree : ∀ x ∈ A, d₀-1 ≤ ((H.star S x).card : ℝ))
    (virtual : V → ℝ)
    (loss : ∀ x : ↥W, ((H.star S (h.vertex x)).card : ℝ) ≤
      (G.star R x.val).card + virtual x.val + 3*(D:ℝ)^((7:ℝ)/8))
    (paid : ∀ x ∈ W, virtual x ≤ slack G p x + 4*(D:ℝ)^((7:ℝ)/8))
    (scale : (μ : ℝ) ≤ β*d₀/8 - 2 - 7*(D : ℝ)^((7:ℝ)/8))
    (Y : Finset V) (sub : Y ⊆ W) (few : Y.card < p) (many : p < μ*Y.card) :
    (p : ℝ) ≤ phi G p Y := by
  have credit (x) (hx : x ∈ W) :
      d₀ - 1 - 7*(D:ℝ)^((7:ℝ)/8) ≤ slack G p x + (G.star R x).card := by
    have initial := degree _ (h.regular ⟨x,hx⟩)
    have actual := loss ⟨x,hx⟩
    linarith only [initial,actual,paid x hx]
  exact reserve_test G p W R credit (h.gap size split) (by linarith only [scale]) Y sub few many

end MultiTotal.FinalStep
