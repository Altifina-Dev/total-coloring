import MultiExpand.Cores
import MultiExpand.Parts
import MultiExpand.Inputs

/-! Initial estimates and neighborhood tests for the same
recoloring. No independent choice of the shore colorings is made. -/

namespace MultiTotal.Expand

open Finset Graph GroupBalance Walk
open scoped Classical
noncomputable section

variable {V E W F I J Z : Type}
    {G : Graph V E} {H : Graph W F} {S : Finset V} {f : V → W} {r : ℕ}
    {K : Finset F} {j : ↥K ↪ E} {R : Finset E}
    {γ η b u : ℝ} {d : ℕ} {Y Y' : H.Painting (Fin r)} {P : PairedParts W}
    {A B : I → Finset V} {D : Graph W Z} {L : Shortcut.Layout V E I J}
    {sides : Finset (Finset W)} {w : W → W → ℝ} {tests : Finset (Finset V)}

variable [DecidableEq W]

structure Counts (f : V → W) (K : Finset F) (j : ↥K ↪ E) (Y : H.Painting (Fin r))
    (P : PairedParts W) (sides : Finset (Finset W))
    (A B : I → Finset V) (L : Shortcut.Layout V E I J) (γ η b : ℝ) (d : ℕ) : Prop where
  ordinary : ∀ i, B i = ∅ → Ordinary H f K Y (A i) b d
  paired : ∀ i, (B i).Nonempty → Bipartite H f K Y P (A i) (B i) (L.grouped i) γ η b d
  part : ∀ k, Part f K j Y P sides d γ (L.part k) (L.boundary k) (L.kind k) (L.beta k)

structure Margins (d r : ℕ) (γ η b : ℝ) : Prop where
  gain : 4*η*d/γ + 4*(d:ℝ)^((4:ℝ)/5) ≤ 5*b*d
  cap : 2+η*(d:ℝ)^2/r ≤ b*d
  small : 3*10^8*(d:ℝ)^((1:ℝ)/3) ≤ (d:ℝ)^((7:ℝ)/8)
  bn : 0 ≤ b

variable [DecidableEq V] [DecidableEq E] [Fintype W] [Fintype Z] [Fintype F]

set_option maxHeartbeats 1600000 in
theorem Counts.initial [Fintype V] [Fintype E]
    (p : Counts f K j Y P sides A B L γ η b d)
    (names : Names G H f K j)
    (iso : ∀ x ∈ S, ∀ y, f y = f x → y = x)
    (live : ∀ x ∈ S, ∀ i, H.Inc (f x) i → i ∈ K)
    (good : Balanced D (S.image f) sides Y P w d γ η b Y')
    (margin : Margins d r γ η b) (zones : Zones A B S)
    (adj : ∀ x, ∃ X ∈ insert ∅ (watch D (S.image f) sides),
      ∀ y ∈ S, (R ∩ G.bundle x y).Nonempty → f y ∈ X)
    (cover : ∀ Z ∈ tests, ∃ X ∈ insert ∅ (watch D (S.image f) sides),
      ∃ X' ∈ insert ∅ (watch D (S.image f) sides), (Z ∩ S).image f ⊆ X ∪ X') :
    Shortcut.Initial G (classes K j Y') A B L d γ b ∧
    Shortcut.PathInputs G (classes K j Y') R A B S u b d (Shortcut.neighborsCost d) ∧
    ∀ c, ∀ Z ∈ tests, ((misses G (classes K j Y') S c ∩ Z).card : ℝ) ≤ Stage.menuMiss d := by
  have pair (i) (ne : (B i).Nonempty) :=
    pair_bounds names good (p.paired i ne) margin.gain margin.cap
  have ord (i) (empty : B i = ∅) := single_bounds names good (p.ordinary i empty)
  have init : Shortcut.Initial G (classes K j Y') A B L d γ b := by
    refine ⟨?_,fun i ne => (pair i ne).1,?_,fun i ne => (pair i ne).2.2.1,
      fun k => (p.part k).each names good margin.small,
      fun k un => (p.part k).all names good un⟩
    · intro i empty
      rw [empty]
      exact (ord i empty).1
    · intro i ne
      rw [Fintype.card_fin]
      exact (pair i ne).2.1
  have inj : Set.InjOn f (↑S : Set V) := fun x hx y _ eq => (iso x hx y eq.symm).symm
  have hit (c) (x) (hx : x ∈ S) := names.hit Y' iso live x hx c
  refine ⟨init,path_inputs zones (names.matching Y') ?_ ?_ init.individual
    (near_of_tests inj hit good.spread adj),blocked_empty inj hit good.spread cover⟩
  · intro c i
    rcases (B i).eq_empty_or_nonempty with emp | ne
    · exact (ord i emp).2 c
    exact (pair i ne).2.2.2.1 c
  · intro c i
    rcases (B i).eq_empty_or_nonempty with emp | ne
    · simpa [hits,emp] using mul_nonneg margin.bn (Nat.cast_nonneg (α := ℝ) d)
    exact (pair i ne).2.2.2.2 c

end
end MultiTotal.Expand
