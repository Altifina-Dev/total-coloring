import MultiTotal.OddCliqueBounds

/-!
# An exact total coloring of the odd clique with parallel edges

For an edge joining x to y, the color records the residue of x+y modulo
the odd order and the copy number. At x choose the residue of 2x and copy
zero. Doubling is injective because the order is odd.
-/

namespace MultiTotal.OddClique

open Finset
open scoped Classical

variable {s r : ℕ}

private def residue (x y : Vertex s) : ℕ :=
  if x.val + y.val < 2 * s + 1 then x.val + y.val else x.val + y.val - (2 * s + 1)

private def color (x y : Vertex s) (i : Fin r) : ℕ := residue x y * r + i.val

private theorem next_block {a b : ℕ} (h : a < b) (i : Fin r) :
    a * r + i.val < b * r := by
  calc
    _ < a * r + r := Nat.add_lt_add_left i.isLt _
    _ = (a + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ h

private theorem color_lt (x y : Vertex s) (i : Fin r) : color x y i < r * (2 * s + 1) := by
  rw [Nat.mul_comm r]
  apply next_block
  unfold residue
  split <;> omega

private theorem decode {x y z w : Vertex s} {i j : Fin r} (h : color x y i = color z w j) :
    residue x y = residue z w ∧ i = j := by
  unfold color at h
  rcases lt_trichotomy (residue x y) (residue z w) with lt | eq | gt
  · have := next_block lt i
    omega
  · rw [eq] at h
    exact ⟨eq, Fin.ext (Nat.add_left_cancel h)⟩
  · have := next_block gt j
    omega

private theorem doubles {x y : Vertex s} (h : residue x x = residue y y) : x = y := by
  apply Fin.ext
  unfold residue at h
  split at h <;> split at h <;> omega

private theorem pairs {x y z w v : Vertex s} (hxy : x < y) (hzw : z < w)
    (i : x = v ∨ y = v) (j : z = v ∨ w = v) (h : residue x y = residue z w) :
    x = z ∧ y = w := by
  change x.val < y.val at hxy
  change z.val < w.val at hzw
  have hi := i.imp (congrArg Fin.val) (congrArg Fin.val)
  have hj := j.imp (congrArg Fin.val) (congrArg Fin.val)
  unfold residue at h
  split at h <;> split at h <;> constructor <;> apply Fin.ext <;> omega

private theorem avoids {x y v : Vertex s} (hxy : x < y) (i : x = v ∨ y = v) :
    residue x y ≠ residue v v := by
  intro h
  change x.val < y.val at hxy
  have hi := i.imp (congrArg Fin.val) (congrArg Fin.val)
  unfold residue at h
  split at h <;> split at h <;> omega

/-- This upper bound does not require either general total-coloring theorem. -/
theorem total (s : ℕ) (hr : 0 < r) : (graph s r).Total (r * (2 * s + 1)) := by
  let i : Fin r := ⟨0, hr⟩
  let u := fun x : Vertex s => color x x i
  let c := fun e : Edge s r => color e.1.val.1 e.1.val.2 e.2
  refine ⟨u, c, ⟨fun _ => color_lt _ _ _, ?_⟩, ?_, ?_⟩
  · intro e eq
    exact (graph s r).ne e (doubles (decode eq).1)
  · intro v e he a ha eq
    obtain ⟨res, copy⟩ := decode eq
    obtain ⟨ex, ey⟩ := pairs e.1.property a.1.property
      (((graph s r).mem_star.mp he).2) (((graph s r).mem_star.mp ha).2) res
    exact Prod.ext (Subtype.ext (Prod.ext ex ey)) copy
  · intro e
    refine ⟨color_lt _ _ _, ?_⟩
    intro v hv eq
    exact avoids e.1.property hv (decode eq).1

theorem index (hs : 0 < s) (hr : 0 < r) : (graph s r).index = r * (2 * s + 1) :=
  le_antisymm (total s hr).edges.index_le (index_lower hs r)

theorem chi (hs : 0 < s) (hr : 0 < r) : (graph s r).chi = (graph s r).delta + r := by
  refine le_antisymm ?_ (chi_lower hs r)
  rw [delta, show 2 * r * s + r = r * (2 * s + 1) by ring]
  exact (total s hr).chi_le

end MultiTotal.OddClique
