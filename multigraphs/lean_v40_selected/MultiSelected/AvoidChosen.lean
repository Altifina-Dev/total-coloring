import MultiSelected.AvoidSteps
import MultiTransfer.Visits
import MultiStep.Stable

/-!
# Selection losses for the realized transfers

The same visits that were tested on the padded host control losses in
every real row of the multigraph menu. Only the surviving named
insertions enter the set of forbidden pairs.
-/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow TotalColoring.Oriented TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E I C Z : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C] [Fintype Z]
    {G : Graph V E} {R F : Finset E} {U Y : C → Finset E}
    {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d n m : ℕ} {u γ g ε ρ N η t l b τ τ₁ κ z w θ b₀ : ℝ} {D : V → ℝ}
    {W : Finset (Finset V)} {X : System C S n (τ₁/d) τ}
    {J : SimpleGraph Z} [DecidableRel J.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {s : X.Screen} {T : Table (misses G U S) m}

set_option maxHeartbeats 1500000 in
theorem PathEstimates.avoid_chosen
    (spec : PathEstimates G U R F A B S u z γ d X)
    (p : ReserveData G R D A B S d N γ η u t l) (inputs : PathInputs G U R A B S u η d b)
    (tests : AvoidTests G A B W)
    (link : X.Multilink J O L j w θ b₀) (H : System.Transfers V C)
    (scale : AvoidScale d n γ ε) (rd : Fintype.card C ≤ d)
    (law : Mixed G R F U S A B e u ρ T) (x : Index (misses G U S) → Pick V m)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (safe : X.SeparatedPicks s x)
    (swaps : Swaps G R F U S A B u x Y d κ g)
    (sets : ∀ c, ∀ Z ∈ W, ((Z ∩ used x c).card : ℝ) ≤ eighth d)
    (sites : ∀ v, ((univ.filter fun c => v ∈ used x c).card : ℝ) ≤ eighth d)
    (eq : H.used = used x)
    (ins : H.inserted = insertPairs G R F u (short A B (remain (actual G R u))) x)
    (v : V) (hv : v ∈ S) :
    X.multi_avoidMass link H v ≤ ε/400*d := by
  have ap : 0 ≤ eighth d := Real.rpow_nonneg (by positivity) _
  have both (v : V) : ((univ.filter fun c => v ∈ H.used c).card : ℝ) ≤ 2*eighth d := by
    rw [eq]
    exact (sites v).trans (by linarith only [ap])
  have degree := H.degree_of_picks x eq (insertPairs_jump G R F u _ x H ins)
    swaps.simple (live := S) (near := X.nearPair s) safe both
  have bound := scale _ rd
  rw [← spec.names.2.1] at bound
  refine le_trans (X.multi_avoid_rows link H (a := 2 * eighth d) (b := 2 * eighth d * (3/d))
    (by positivity) (by positivity) ?_ ?_ degree v hv (both v)) bound
  · intro c y hy
    rw [(spec.names.2.2 c).1, eq]
    rw [eq] at hy
    exact p.avoid_first tests ap (sets c) (inputs.matching c) (inputs.occupied c)
      (law.closed inputs.matching x pos c) y hy
  · intro c y _
    obtain ⟨_,hr,hk,_⟩ := spec.names.2.2 c
    rw [hr,hk,eq]
    have loss := p.avoid_jump tests ap (sets c) F y
    rw [← spec.names.2.1] at loss
    exact loss.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [ap]) (by norm_num)) (X.kernels c).cap_nn)

end
end MultiTotal.Walk

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)
    {A B : K → Finset (↥(active G P N d))}

theorem avoid_tests (sides : Sides G P (active G P N d) A B) :
    AvoidTests (induced (G.padHost P Q) (active G P N d)) A B (visitFamily G P Q) := by
  constructor
  · intro x
    refine ⟨_,visit_neighbors G P Q x.val,?_⟩
    intro y e he
    simp only [Graph.bundle,mem_filter,mem_univ,true_and] at he
    obtain ⟨ne,ax,ay⟩ := he
    rw [induced_inc] at ax ay
    have neq : x.val ≠ y.val := fun eq => ne (Subtype.ext eq)
    refine mem_visitClip.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨e.val,mem_univ _,?_⟩)
    rcases ax with a | b <;> rcases ay with i | j
    · exact (neq (a.symm.trans i)).elim
    · exact Or.inl ⟨a,j⟩
    · exact Or.inr ⟨i,b⟩
    · exact (neq (b.symm.trans j)).elim
  · intro k
    obtain ⟨i,_,ha,hb⟩ := sides k
    refine ⟨_,visit_union G P Q i,?_⟩
    intro x hx
    apply mem_visitClip.mpr
    rcases mem_union.mp hx with left | right
    · have h : x.val ∈ (P.part i).map Function.Embedding.inl := ha ▸ mem_map.mpr ⟨x,left,rfl⟩
      obtain ⟨y,hy,eq⟩ := mem_map.mp h
      exact mem_union_left _ ((block_pad G P _ _).mpr (eq ▸ block_original G P N d hy))
    have h : x.val ∈ (P.part (P.opposite i)).map Function.Embedding.inl :=
      hb ▸ mem_map.mpr ⟨x,right,rfl⟩
    obtain ⟨y,hy,eq⟩ := mem_map.mp h
    exact mem_union_right _ ((block_pad G P _ _).mpr (eq ▸ block_original G P N d hy))

end
end MultiTotal.Stage
