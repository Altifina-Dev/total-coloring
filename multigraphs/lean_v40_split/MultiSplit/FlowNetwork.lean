import MultiSplit.Flow
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
For the two nested partitions on either side, use a single return
vertex. An original arc runs from a fine left label to a fine right
label. The other arcs aggregate the fine labels into coarse ones.
-/

namespace MultiTotal.Division.Network

open Finset
open scoped Classical
noncomputable section

variable {E L R U V M : Type} [AddCommMonoid M]

def group [Fintype E] [DecidableEq L] (a : E → L) (x : E → M) (l : L) : M :=
  ∑ e, if a e = l then x e else 0

private theorem combine [Fintype E] [Fintype L] [DecidableEq L] [DecidableEq U]
    (a : E → L) (u : L → U) (x : E → M) :
    group u (group a x) = group (u ∘ a) x := by
  ext i
  calc
    _ = ∑ l, ∑ e, if a e = l then (if u l = i then x e else 0) else 0 := by
      unfold group
      refine sum_congr rfl fun l _ => ?_
      by_cases h : u l = i <;> simp [h]
    _ = _ := by rw [sum_comm]; simp [group]

private theorem regroup [Fintype E] [Fintype L] [DecidableEq L] (a : E → L) (x : E → M) :
    ∑ i, group a x i = ∑ e, x e := by
  unfold group
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by simp

private abbrev Labels (L R U V : Type) := (L ⊕ R) ⊕ (U ⊕ V)
private abbrev Arc (E L R U V : Type) := E ⊕ Labels L R U V

private def src (a : E → L) (u : L → U) : Arc E L R U V → Option (Labels L R U V)
  | .inl e => some (.inl (.inl (a e)))
  | .inr (.inl (.inl l)) => some (.inr (.inl (u l)))
  | .inr (.inl (.inr r)) => some (.inl (.inr r))
  | .inr (.inr (.inl _)) => none
  | .inr (.inr (.inr j)) => some (.inr (.inr j))

private def dst (b : E → R) (v : R → V) : Arc E L R U V → Option (Labels L R U V)
  | .inl e => some (.inl (.inr (b e)))
  | .inr (.inl (.inl l)) => some (.inl (.inl l))
  | .inr (.inl (.inr r)) => some (.inr (.inr (v r)))
  | .inr (.inr (.inl i)) => some (.inr (.inl i))
  | .inr (.inr (.inr _)) => none

variable [Fintype E] [Fintype L] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (a : E → L) (b : E → R) (u : L → U) (v : R → V)

private def load (x : E → M) : Arc E L R U V → M
  | .inl e => x e
  | .inr (.inl (.inl l)) => group a x l
  | .inr (.inl (.inr r)) => group b x r
  | .inr (.inr (.inl i)) => group (u ∘ a) x i
  | .inr (.inr (.inr j)) => group (v ∘ b) x j

private theorem equations (w : Arc E L R U V → M) :
    (∀ i, group (src a u) w i = group (dst b v) w i) ↔
      ((∑ i, w (.inr (.inr (.inl i)))) = ∑ j, w (.inr (.inr (.inr j)))) ∧
      ((∀ l, group a (fun e => w (.inl e)) l = w (.inr (.inl (.inl l)))) ∧
       (∀ r, w (.inr (.inl (.inr r))) = group b (fun e => w (.inl e)) r)) ∧
      ((∀ i, group u (fun l => w (.inr (.inl (.inl l)))) i = w (.inr (.inr (.inl i)))) ∧
       (∀ j, w (.inr (.inr (.inr j))) = group v (fun r => w (.inr (.inl (.inr r)))) j)) := by
  simp [group, Option.forall, Sum.forall, Fintype.sum_sum_type, src, dst]

private theorem balanced (w : Arc E L R U V → M) :
    (∀ i, group (src a u) w i = group (dst b v) w i) ↔
      w = load a b u v (fun e => w (.inl e)) := by
  rw [equations]
  constructor
  · rintro ⟨_,⟨left,right⟩,high,low⟩
    rw [← funext left, combine] at high
    rw [funext right, combine] at low
    funext d
    rcases d with e | ((l | r) | (i | j))
    · rfl
    · exact (left l).symm
    · exact right r
    · exact (high i).symm
    · exact low j
  · intro h
    let x := fun e => w (.inl e)
    have ok : ∀ i, group (src a u) (load a b u v x) i =
        group (dst b v) (load a b u v x) i := by
      rw [equations]
      simp only [load, combine, regroup, implies_true, and_self]
    rw [← equations, h]
    exact ok

private theorem positive {J : Type} [DecidableEq J] (p : E → J) (x : E → ℝ)
    (nn : ∀ e, 0 ≤ x e) (j : J) : 0 ≤ group p x j := by
  apply sum_nonneg
  intro e _
  split
  · exact nn e
  · exact le_rfl

def Rounded {J : Type} [DecidableEq J] (p : E → J) (x : E → ℝ) (f : E → ℕ) : Prop :=
  ∀ i, ⌊group p x i⌋₊ ≤ group p f i ∧ group p f i ≤ ⌈group p x i⌉₊

theorem integral_groups (x : E → ℝ) (nn : ∀ e, 0 ≤ x e) :
    ∃ f : E → ℕ, (∀ e, ⌊x e⌋₊ ≤ f e ∧ f e ≤ ⌈x e⌉₊) ∧
      Rounded a x f ∧ Rounded b x f ∧ Rounded (u ∘ a) x f ∧ Rounded (v ∘ b) x f := by
  let w := load a b u v x
  have pos : ∀ d, 0 ≤ w d := by
    rintro (e | ((l | r) | (i | j)))
    · exact nn e
    · exact positive a x nn l
    · exact positive b x nn r
    · exact positive (u ∘ a) x nn i
    · exact positive (v ∘ b) x nn j
  obtain ⟨z,hz,cons⟩ := integral (src a u) (dst b v) w pos
    ((balanced a b u v w).mpr rfl)
  let f (e) := z (.inl e)
  have eq : z = load a b u v f := (balanced a b u v z).mp cons
  rw [eq] at hz
  exact ⟨f, fun e => hz (.inl e), fun l => hz (.inr (.inl (.inl l))),
    fun r => hz (.inr (.inl (.inr r))), fun i => hz (.inr (.inr (.inl i))),
    fun j => hz (.inr (.inr (.inr j)))⟩

end
end MultiTotal.Division.Network
