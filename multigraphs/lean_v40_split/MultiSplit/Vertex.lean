import MultiTotalNext.RoundSets
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! The degree, prescribed-class and signed tests in Lemma 14.2.
Each end contributes at most one degree, p classes and one signed
coefficient. On an edge set aside for a high vertex, the signed
coefficients of the two ends cancel. -/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical
noncomputable section

abbrev VertexTest (V J : Type) (p : ℕ) := V ⊕ (V × Fin p) ⊕ J

variable {V E J : Type} [DecidableEq V] [DecidableEq J] {p : ℕ}
    (G : Graph V E) (X W : Finset V) (cell : V → Option J) (side : V → Bool)
    (lab : V → E → Fin p → Bool)

def vertexSign (i : J) (x : V) : ℝ :=
  if cell x = some i then (if x ∈ W then -1 else 1) * (if side x then 1 else -1) else 0

private def endpointTest (x : V) (e : E) : VertexTest V J p → ℝ
  | .inl y => if y = x then (if y ∉ X then 1 else 0) else 0
  | .inr (.inl (y,j)) => if y = x then (if y ∈ W ∧ lab y e j = true then 1 else 0) else 0
  | .inr (.inr i) => vertexSign W cell side i x

def vertexWeight (i : VertexTest V J p) (e : E) : ℝ :=
  endpointTest X W cell side lab (G.a e) e i + endpointTest X W cell side lab (G.b e) e i

private theorem endpoint_bound [Fintype V] [Fintype J] (x : V) (e : E) :
    ∑ i, |endpointTest X W cell side lab x e i| ≤ (p : ℝ) + 2 := by
  let f := endpointTest X W cell side lab x e
  have deg : ∑ y, |f (.inl y)| ≤ 1 := by
    rw [sum_eq_single x]
    · by_cases hx : x ∈ X <;> simp [f, endpointTest, hx]
    · intro y _ ne
      simp [f, endpointTest, ne]
    · simp
  have classes : ∑ y : V × Fin p, |f (.inr (.inl y))| ≤ p := by
    rw [Fintype.sum_prod_type, sum_eq_single x]
    · calc
        _ ≤ ∑ _j : Fin p, (1 : ℝ) := by
          refine sum_le_sum fun j _ => ?_
          simp only [f, endpointTest, ite_true]
          split <;> simp
        _ = _ := by simp
    · intro y _ ne
      simp [f, endpointTest, ne]
    · simp
  have signed : ∑ i : J, |f (.inr (.inr i))| ≤ 1 := by
    cases hx : cell x with
    | none => simp [f, endpointTest, vertexSign, hx]
    | some j =>
      rw [sum_eq_single j]
      · by_cases hw : x ∈ W <;> cases hs : side x <;> simp [f, endpointTest, vertexSign, hx, hw, hs]
      · intro i _ ne
        simp [f, endpointTest, vertexSign, hx, Ne.symm ne]
      · simp
  change ∑ i, |f i| ≤ _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  linarith only [deg, classes, signed]

theorem vertex_bound [Fintype V] [Fintype J] (e : E) :
    ∑ i, |vertexWeight G X W cell side lab i e| ≤ 2 * (p : ℝ) + 4 := by
  unfold vertexWeight
  refine (sum_le_sum fun _ _ => abs_add_le _ _).trans ?_
  rw [sum_add_distrib]
  linarith only [endpoint_bound X W cell side lab (G.a e) e,
    endpoint_bound X W cell side lab (G.b e) e]

theorem vertex_zero (sep : Disjoint X W) (cells : ∀ x, cell x = none ↔ x ∈ X)
    {e : E} (hit : inSet G X e) (i : VertexTest V J p) :
    vertexWeight G X W cell side lab i e = 0 := by
  have vanish (x : V) (hx : x ∈ X) : endpointTest X W cell side lab x e i = 0 := by
    have away := disjoint_left.mp sep hx
    rcases i with y | (⟨y,j⟩ | k)
    · by_cases eq : y = x <;> simp [endpointTest, eq, hx]
    · by_cases eq : y = x <;> simp [endpointTest, eq, away]
    · simp [endpointTest, vertexSign, (cells x).mpr hx]
  rw [vertexWeight, vanish _ hit.1, vanish _ hit.2, add_zero]

theorem vertex_cancel {e : E} {u v : V} (ends : G.Joins e u v) (hu : u ∈ W)
    (hv : v ∉ W) (same : cell u = cell v) (sign : side u = side v) (i : J) :
    vertexWeight G X W cell side lab (.inr (.inr i)) e = 0 := by
  rcases ends with ⟨left, right⟩ | ⟨left, right⟩ <;>
    by_cases h : cell v = some i <;> cases hs : side v <;>
    simp [vertexWeight, endpointTest, vertexSign, left, right, same, sign, hu, hv, h, hs]

omit [DecidableEq J] in
private theorem on_star (A : Finset E) (x : V) (w : E → ℝ) :
    (∑ e ∈ A, ((if x = G.a e then w e else 0) + (if x = G.b e then w e else 0))) =
      ∑ e ∈ G.star A x, w e := by
  rw [Graph.star, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases ha : x = G.a e
  · subst x
    simp [Graph.Inc, G.ne e]
  · by_cases hb : x = G.b e
    · subst x
      simp [Graph.Inc, ha]
    · simp [Graph.Inc, ha, Ne.symm ha, hb, Ne.symm hb]

theorem vertex_degree (A : Finset E) {x : V} (hx : x ∉ X) :
    (∑ e ∈ A, vertexWeight G X W cell side lab (.inl x) e) = ((G.star A x).card : ℝ) := by
  simpa [vertexWeight, endpointTest, hx] using on_star G A x (fun _ => 1)

theorem vertex_class (A : Finset E) {x : V} (hx : x ∈ W) (j : Fin p) :
    (∑ e ∈ A, vertexWeight G X W cell side lab (.inr (.inl (x,j))) e) =
      (((G.star A x).filter fun e => lab x e j = true).card : ℝ) := by
  have eq := on_star G A x (fun e => if lab x e j = true then 1 else 0)
  rw [← sum_filter] at eq
  simpa [vertexWeight, endpointTest, hx] using eq

theorem vertex_signed [Fintype V] (A : Finset E) (i : J) :
    (∑ e ∈ A, vertexWeight G X W cell side lab (.inr (.inr i)) e) =
      ∑ x, vertexSign W cell side i x * (G.star A x).card := by
  let f := vertexSign W cell side i
  calc
    _ = ∑ e ∈ A, ∑ x, ((if x = G.a e then f x else 0) + (if x = G.b e then f x else 0)) := by
      refine sum_congr rfl fun e _ => ?_
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp [vertexWeight, endpointTest, f]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [on_star G A x (fun _ => f x), sum_const, nsmul_eq_mul, mul_comm]

end
end MultiTotal.Division
