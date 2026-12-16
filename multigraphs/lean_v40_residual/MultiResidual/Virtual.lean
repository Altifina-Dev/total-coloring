import MultiAccounting.SplitHits
import MultiEntry.ReserveResult

/-! At an original vertex of an ungrouped part, nonvirtual names
are exactly the kept names of the initial graph. The complementary
virtual class is large, and the reserve split controls its size at
that same vertex. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Division Accounting
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J]

section Label

variable {U F : Type} [Fintype U] [DecidableEq F] {H : Graph (V ⊕ U) F} {A : Finset F}
    {S : Support C G H A d} (R : Setup B S p)

private theorem virtual_label (x : B.Point U) (hx : x ∈ R.frame.pad) :
    ∃ i, ∀ D, R.plan.cl D x i = ((S.graph B).star (D ∩ R.frame.virtual) x).card := by
  obtain ⟨i,hi⟩ := R.virt x hx
  refine ⟨i,fun D => ?_⟩
  unfold Plan.cl
  rw [R.planned.labels]
  apply congrArg card
  ext e
  simp only [mem_filter,mem_star,mem_inter,hi,Setup.frame,Padding.virtual,mem_univ,true_and]
  tauto

private theorem pad_degree (x : B.Point U) (hx : x ∈ R.frame.pad) :
    ((S.graph B).star univ x).card = d :=
  R.regular x (mem_union_left _ (R.pad_sub hx))

end Label

variable {Q : G.PadGraphs C.pads N d} {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "H" => Support.graph (C.support G Q reg) B

theorem virtual_split (h : Entry.Reserved R.frame O k N j z)
    (x : B.Point (C.Aux G N d)) (hx : x ∈ R.frame.pad) :
    |(((H).star (O ∩ R.frame.virtual) x).card:ℝ) -
        (k:ℝ)/d*((H).star R.frame.virtual x).card| ≤ a₁ p z+5 := by
  obtain ⟨i,eq⟩ := virtual_label R x hx
  have bound := h.classes x (mem_union_left _ (R.pad_sub hx)) i
  rw [eq,eq,show R.frame.A = univ from rfl,univ_inter] at bound
  exact bound

theorem nonvirtual_degree (virt : R.W = G.virt C.pads Q)
    (U : Finset ↥(G.activePad P C.K C.opp Q)) (i : C.K) (x : V) (hx : x ∈ P.part i.val) :
    ((H).star (U \ R.frame.virtual) (B.project (.inl x))).card =
      (G.star (actualNames C G Q U) x).card := by
  let M := fun _ : Fin 1 => U
  exact (long_star R virt M 0 i (.inl ⟨x,hx⟩)).trans (original_star C G Q M 0 x)

theorem virtual_degree (virt : R.W = G.virt C.pads Q)
    (i : C.K) (x : V) (hx : x ∈ P.part i.val) :
    ((H).star R.frame.virtual (B.project (.inl x))).card + (G.star (G.keptEdges P) x).card = d := by
  have all : actualNames C G Q univ = G.keptEdges P := by
    ext e
    rw [mem_actualNames]
    exact ⟨fun h => h.choose,fun he => ⟨he,mem_univ _⟩⟩
  have pad : B.project (.inl x) ∈ R.frame.pad :=
    Prepare.padMap_mem B N i (.inl (.inl ⟨x,hx⟩))
  rw [add_comm,← all,← nonvirtual_degree R virt univ i x hx,Factor.star_sub _ (subset_univ _)]
  exact pad_degree R _ pad

theorem virtual_lower (h : Entry.Reserved R.frame O k N j z)
    (virt : R.W = G.virt C.pads Q) (regularity : ∀ x, G.deg x = d)
    (bounds : G.PadBounds P N d) (dp : 0 < d) (i : C.K) (x : V) (hx : x ∈ P.part i.val) :
    0.9999*(k:ℝ) - (a₁ p z+5) ≤
      (((H).star (O ∩ R.frame.virtual) (B.project (.inl x))).card:ℝ) := by
  have pad : B.project (.inl x) ∈ R.frame.pad :=
    Prepare.padMap_mem B N i (.inl (.inl ⟨x,hx⟩))
  have low := (abs_le.mp (virtual_split R h _ pad)).1
  have eq := congrArg (Nat.cast : ℕ → ℝ) (virtual_degree R virt i x hx)
  rw [Nat.cast_add] at eq
  have large : 0.9999*(d:ℝ) ≤ ((H).star R.frame.virtual (B.project (.inl x))).card := by
    linarith only [eq,G.kept_cap P regularity bounds hx]
  have pos : 0 < (d:ℝ) := by exact_mod_cast dp
  have prop := mul_le_mul_of_nonneg_left large (div_nonneg (Nat.cast_nonneg k) pos.le)
  rw [mul_left_comm,div_mul_cancel₀ _ pos.ne'] at prop
  linarith only [low,prop]

theorem virtual_budget (h : Entry.Reserved R.frame O k N j z)
    (virt : R.W = G.virt C.pads Q) (regularity : ∀ x, G.deg x = d)
    (bounds : G.PadBounds P N d) (dp : 0 < d) {late : ℕ}
    (upper : (late:ℝ) ≤ 2*(20*z)*d)
    (cost : 4*(d:ℝ)^((7:ℝ)/8) + (a₁ p z+5) ≤ z*d/2)
    (i : C.K) (x : V) (hx : x ∈ P.part i.val) :
    (late:ℝ) - 2 - ((H).star (O ∩ R.frame.virtual) (B.project (.inl x))).card +
        4*(d:ℝ)^((7:ℝ)/8) ≤ (late:ℝ) - late/10 := by
  have near : |(k:ℝ) - 5*z*d| ≤ 1 := h.near
  have lo := virtual_lower R h virt regularity bounds dp i x hx
  linarith only [lo,upper,cost,(abs_le.mp near).1,Nat.cast_nonneg late (α := ℝ)]

end
end MultiTotal.Residual
