import TotalColoring.KernelJumpBase

/-! On original vertices of a paired block the surviving class is
exactly the one with the nonvirtual label. Summing its split estimate
over a part controls the total jump mass. -/

namespace TotalColoring.Host.Parts

open Finset Reserve Split
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L γ : ℝ} {d N j : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

theorem jump_base_label (x : V) :
    classCount (P.host G R) (P.lab G R) (.inl x) false = (P.keep G).degree x := by
  have eq : ((P.host G R).neighborFinset (.inl x)).filter
      (fun y => P.lab G R (.inl x) y = false) = (P.base G L d).neighborFinset (.inl x) := by
    ext y
    rw [mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      lab, decide_eq_false_iff_not]
    exact ⟨fun h => Or.resolve_right h.1 h.2, fun e => ⟨.inl e,
      SimpleGraph.disjoint_left.mp (P.edge_disjoint G R) _ _ e⟩⟩
  rw [classCount, eq, SimpleGraph.card_neighborFinset_eq_degree, P.base_original]

theorem jump_exit_label (sub : Q ≤ P.host G R) (i : I) (paired : P.opposite i ≠ i)
    (x : V) (hx : x ∈ P.part i) :
    classCount Q (P.lab G R) (.inl x) false = (P.strip G L d Q).degree (.inl x) := by
  have long : Sum.inl x ∈ P.longSet G L d i := (P.mem_longSet G i _).mpr ⟨.inl ⟨x, hx⟩, rfl⟩
  have eq : (Q.neighborFinset (.inl x)).filter (fun y => P.lab G R (.inl x) y = false) =
      (P.strip G L d Q).neighborFinset (.inl x) := by
    ext y
    rw [mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      lab, decide_eq_false_iff_not]
    constructor
    · rintro ⟨edge, notVirtual⟩
      have base : (P.base G L d).Adj (.inl x) y := Or.resolve_right (sub edge) notVirtual
      rcases y with y | aux
      · exact (P.strip_original G Q x y).mpr edge
      · exact False.elim base
    · intro edge
      have base := P.outside_base G R Q (fun _ _ h => .inl (sub h)) i _ long y edge.1
        (fun short => edge.2.2 (P.aux_short G i paired y short))
      exact ⟨edge.1, SimpleGraph.disjoint_left.mp (P.edge_disjoint G R) _ _ base⟩
  rw [classCount, eq, SimpleGraph.card_neighborFinset_eq_degree]

variable (jump : Jump (P.host G R) Q (P.lab G R) d N j)
    (share_eq : share j = γ / 4)

include jump share_eq

theorem jump_exit (big : 80 ≤ γ * d) (i : I) (paired : P.opposite i ≠ i)
    (x : V) (hx : x ∈ P.part i) :
    |Q.maxDegree * P.jumpRow G Q (.inl x) - γ / 4 * (P.keep G).degree x| ≤ 5 := by
  have eq := jump.classes (.inl x) false
  rw [P.jump_base_label G R, P.jump_exit_label G R Q jump.sub i paired x hx, share_eq] at eq
  have low := (P.jump_bounds G R Q jump share_eq big (.inl x)).2.1
  have pos : (0 : ℝ) < Q.maxDegree := by linarith only [low, big]
  rw [P.jump_degree, mul_div_cancel₀ _ pos.ne']
  exact eq

theorem jump_mass_error (big : 80 ≤ γ * d) (i : I) (paired : P.opposite i ≠ i) :
    |Q.maxDegree * P.jumpMass G Q i - γ / 4 * P.load G i| ≤ 5 * (P.part i).card := by
  rw [jumpMass, originalPart, sum_map, load, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ P.part i, (5 : ℝ) :=
      sum_le_sum fun x hx => P.jump_exit G R Q jump share_eq big i paired x hx
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem jump_paired (big : 400000 ≤ γ * d) (reg : G.IsRegularOfDegree d)
    (bounds : P.Bounds G d L) (i : I) (paired : P.opposite i ≠ i)
    (x) (hx : x ∈ P.originalPart G L d i) : P.jumpRow G Q x ≤ 2 / 10000 := by
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
  have room : 80 ≤ γ * d := by linarith only [big]
  have low := (P.jump_bounds G R Q jump share_eq room (.inl v)).2.1
  have pos : (0 : ℝ) < Q.maxDegree := by linarith only [low, big]
  have gp : 0 ≤ γ := (pos_of_mul_pos_left (by linarith only [big] : 0 < γ * d)
    (Nat.cast_nonneg d)).le
  have cap := mul_le_mul_of_nonneg_left (P.keep_cap G reg bounds i hv) gp
  have err := (abs_le.mp (P.jump_exit G R Q jump share_eq room i paired v hv)).2
  change P.jumpRow G Q (.inl v) ≤ _
  apply le_of_mul_le_mul_left _ pos
  linarith only [err, cap, big, low]

end
end TotalColoring.Host.Parts
