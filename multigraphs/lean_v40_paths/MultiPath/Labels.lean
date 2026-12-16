import MultiWalk.Delete
import TotalColoring.EdgeLoad

/-!
## Naming the reserve jumps of stopped paths

For each unordered vertex pair use a fixed surviving edge name whenever
there is one. Otherwise every positive jump on that pair uses a shortcut.
The choice is independent of the direction and the damping parameters.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E : Type}

private def chooseName (B : Finset E) : Option E :=
  if h : B.Nonempty then some (Classical.choose h) else none

private theorem chosen_mem {B : Finset E} {e : E} (h : chooseName B = some e) : e ∈ B := by
  unfold chooseName at h
  split at h
  · rename_i ne
    obtain rfl := Option.some.inj h
    exact Classical.choose_spec ne
  · contradiction

private theorem chosen_empty {B : Finset E} (h : chooseName B = none) : B = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro ne
  unfold chooseName at h
  split at h <;> contradiction

variable [Fintype E] [DecidableEq E] (G : Graph V E) (R F : Finset E)
    (u : ℝ) (K : Matrix V V ℝ)

/-- The label of a jump in the kernel with reserve R and protected set F. -/
def pick (G : Graph V E) (R F : Finset E) (_u : ℝ) (_K : Matrix V V ℝ)
    (x y : V) : Option E :=
  chooseName ((R \ F) ∩ G.bundle x y)

theorem pick_symm (x y : V) : pick G R F u K x y = pick G R F u K y x := by
  have eq : G.bundle x y = G.bundle y x := by
    ext e
    simp only [Graph.bundle, mem_filter]
    grind
  rw [pick, pick, eq]

theorem pick_some {x y : V} {e : E} (h : pick G R F u K x y = some e) :
    e ∈ R ∧ e ∉ F ∧ e ∈ G.bundle x y := by
  obtain ⟨hr, hb⟩ := mem_inter.mp (chosen_mem h)
  exact ⟨(mem_sdiff.mp hr).1, (mem_sdiff.mp hr).2, hb⟩

theorem pick_edge {x y : V} {e : E} (h : pick G R F u K x y = some e) :
    sameEdge (G.a e) (G.b e) x y := by
  obtain ⟨ne, hx, hy⟩ := (mem_filter.mp (pick_some G R F u K h).2.2).2
  grind [sameEdge, Graph.Inc]

theorem pick_valid {σ z : ℝ} (factor : σ * z ≤ 1) (x y : V)
    (pos : 0 < damped (actual G (R \ F) u) K σ z x y) :
    match pick G R F u K x y with
    | none => 0 < K x y
    | some e => e ∈ R ∧ e ∉ F ∧ e ∈ G.bundle x y := by
  cases h : pick G R F u K x y with
  | none =>
    have zero : actual G (R \ F) u x y = 0 := by
      rw [actual_apply, chosen_empty h, card_empty, Nat.cast_zero, zero_div]
    simp only [damped, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero,
      mul_zero, zero_add] at pos
    exact pos_of_mul_pos_right pos (sub_nonneg.mpr factor)
  | some e => exact pick_some G R F u K h

variable [Fintype V] (D : Finset E)

theorem pick_card (x : V) :
    (univ.filter fun y => ∃ e ∈ D, pick G R F u K x y = some e).card ≤ (G.star D x).card := by
  let f (e : E) := if G.a e = x then G.b e else G.a e
  refine (card_le_card ?_).trans (card_image_le (s := G.star D x) (f := f))
  intro y hy
  obtain ⟨e, hd, he⟩ := (mem_filter.mp hy).2
  obtain ⟨ne, hx, hy⟩ := (mem_filter.mp (pick_some G R F u K he).2.2).2
  refine mem_image.mpr ⟨e, G.mem_star.mpr ⟨hd, hx⟩, ?_⟩
  unfold f
  split <;> grind [Graph.Inc]

/-- Row bound for the forbidden relation in JumpData.forbidden_use. -/
theorem pick_few {d : ℝ} (fee : ∀ x, ((G.star D x).card : ℝ) ≤ d) (x : V) :
    ((univ.filter fun y => ∃ e ∈ D, pick G R F u K x y = some e).card : ℝ) ≤ d :=
  (Nat.cast_le.mpr (pick_card G R F u K D x)).trans (fee x)

end
end MultiTotal.Walk
