import MultiWalk.Actual
import MultiWalk.Density
import MultiWalk.CutNumbers

/-! No small cut of the reserve kernel on unions of whole paired
cores and live vertices. The names of the restored graph, actual
edges, virtual edges and reserve are all in a single ambient type. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- H consists of the actual edges in the padded graph, Z is the
ordinary virtual set and K represents the original graph. O is the
ordinary padding region, L the live set and C the paired cores.
The parameter N measures the test window in multiples of the degree. -/
structure CutData (G : Graph V E) (H Z K R : Finset E) (L O : Finset V)
    (C : I → Finset V) (Q : Matrix V V ℝ)
    (d : ℕ) (N k β α u w a b : ℝ) : Prop where
  dp : 0 < (d : ℝ)
  bp : 0 < β
  ap : 0 < α
  wp : 0 < w
  up : 0 < u
  param : 100 * β = k * α
  tiny : 6 * β ≤ k / 4
  en : 0 ≤ 2 * a + b
  normal : u ≤ w * d
  scale : (2 * a + b) * (1.9 * N * d) ≤ w * β * d^2
  step : ∀ x y, actual G R u x y ≤ Q x y
  point : ∀ x, w * (G.star H x).card ≤ (G.star R x).card + b
  close : ∀ T : Finset V, (T.card : ℝ) ≤ 1.9 * N * d →
    |Factor.count G R T - w * Factor.count G H T| ≤ a * T.card
  degree : ∀ x ∈ O, (G.star H x).card ≤ d
  virtual : Z ⊆ H
  padding : ∀ x ∈ O, 0.9 * (d : ℝ) ≤ (G.star Z x).card
  thin : ∀ T : Finset V, (T.card : ℝ) ≤ 1.9 * N * d →
    2 * Factor.count G Z T ≤ 0.05 * (d : ℝ) * (T ∩ O).card
  away : ∀ i, Disjoint (C i) O
  restored : ∀ e ∈ K \ H, (G.a e ∈ O ∧ G.b e ∈ O) ∨ ∃ i, G.a e ∈ C i ∧ G.b e ∈ C i
  reg : ∀ x ∉ O, (G.star K x).card = d
  density : ∀ X, Disjoint X O → (X.card : ℝ) ≤ 1.9 * N * d →
    (∀ i, C i ⊆ X ∨ Disjoint (C i) X) → k / 4 * d ≤ ((X ∩ L).card : ℝ) →
    2 * Factor.count G K X ≤ (1 - α) * d * X.card

variable {G : Graph V E} {H Z K R : Finset E} {L O : Finset V}
    {C : I → Finset V} {Q : Matrix V V ℝ} {d : ℕ} {N k β α u w a b : ℝ}

theorem CutData.no_small (p : CutData G H Z K R L O C Q d N k β α u w a b)
    (T : Finset V) (size : (T.card : ℝ) ≤ 1.9 * N * d)
    (whole : ∀ i, C i ⊆ T ∨ Disjoint (C i) T)
    (many : k / 2 * d ≤ ((T ∩ L).card : ℝ)) (small : cut Q T < 3.5 * β * d) : False := by
  have cmp : ((R ∩ G.boundary T).card : ℝ) / u ≤ cut Q T := by
    rw [← actual_cut]
    unfold cut
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => p.step x y
  have charge := transfer G H R T (p.close T size) (fun x _ => p.point x)
  have low := actual_small p.dp p.wp p.up p.bp p.en p.normal size p.scale
    (cmp.trans_lt small) charge
  have few := virtual_few p.dp p.bp low (padding_cut G H Z T O p.virtual p.padding (p.thin T size))
  let X := T \ (T ∩ O)
  have sub : X ⊆ T := sdiff_subset
  have clean : Disjoint X O := by
    refine disjoint_left.mpr fun x hx ho => ?_
    obtain ⟨ht,ne⟩ := mem_sdiff.mp hx
    exact ne (mem_inter.mpr ⟨ht,ho⟩)
  have blocks (i) : C i ⊆ X ∨ Disjoint (C i) X := by
    rcases whole i with yes|no
    · exact .inl fun x hx => mem_sdiff.mpr ⟨yes hx,fun both =>
        disjoint_left.mp (p.away i) hx (mem_inter.mp both).2⟩
    exact .inr (no.mono_right sub)
  have live : k / 4 * d ≤ ((X ∩ L).card : ℝ) := by
    have remain : T ∩ L ⊆ (X ∩ L) ∪ (T ∩ O) := by
      intro x hx
      by_cases ho : x ∈ T ∩ O
      · exact mem_union_right _ ho
      obtain ⟨ht,hl⟩ := mem_inter.mp hx
      exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨ht,ho⟩,hl⟩)
    have bd : ((T ∩ L).card : ℝ) ≤ ((X ∩ L).card : ℝ) + (T ∩ O).card := by
      exact_mod_cast (card_le_card remain).trans (card_union_le _ _)
    linarith only [bd,many,few,mul_le_mul_of_nonneg_right p.tiny p.dp.le]
  have gap := p.density X clean ((Nat.cast_le.mpr (card_le_card sub)).trans size) blocks live
  have cutX := density_cut G H K O X C p.restored clean blocks (fun x hx => by
    rw [p.reg x hx]) gap
  have cost : ((H ∩ G.boundary X).card : ℝ) ≤
      ((H ∩ G.boundary T).card : ℝ) + (d : ℝ) * (T ∩ O).card := by
    exact_mod_cast shed G H T (T ∩ O) inter_subset_left (fun x hx => p.degree x (mem_inter.mp hx).2)
  exact final_contradiction p.dp p.bp p.ap p.param
    (live.trans (Nat.cast_le.mpr (card_le_card inter_subset_left))) (cutX.trans cost) low few

end
end MultiTotal.Walk
