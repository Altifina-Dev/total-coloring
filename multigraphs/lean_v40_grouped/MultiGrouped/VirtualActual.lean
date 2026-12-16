import MultiGrouped.Actual
import MultiGrouped.Padding
import MultiGrouped.Virtual

/-!
The selected padding blocks cover exactly the vertices that are
neither grouped nor exterior. At each old vertex of a selected
part the restriction to those parts leaves its kept star intact.
-/

namespace MultiTotal.Graph.Grouping

open Finset TotalColoring.Host
open scoped Classical

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    [DecidableEq V] (C : Grouping P J) (G : Graph V E) {μ N d : ℕ}

theorem pad_inner (v : G.PadVertex C.pads N d) :
    v ∈ inner (G.padEmbed C.pads N d) univ ↔ ¬ C.inside v ∧ ¬ Packing.outer P v := by
  rw [inner_univ_iff]
  constructor
  · rintro ⟨i,u,rfl⟩
    have old (x : V) (eq : G.padEmbed C.pads N d i u = .inl x) : x ∈ P.part i.val := by
      rcases u with (y | p | b) | z
      · have same : y.val = x := Sum.inl.inj eq
        exact same ▸ y.property
      · exact (Sum.inr_ne_inl eq).elim
      · exact (Sum.inr_ne_inl eq).elim
      · exact (Sum.inr_ne_inl eq).elim
    constructor
    · rintro ⟨j,x,hx,eq⟩
      obtain ⟨t,off,mem⟩ := C.index hx
      exact off ((P.unique (old x eq) mem) ▸ i.property)
    · rintro ⟨x,out,eq⟩
      exact out i.val (old x eq)
  · rintro ⟨off,out⟩
    by_contra miss
    obtain ⟨x,eq,ext⟩ := G.padExterior C.pads (v := v) (fun i y a => miss ⟨i,y,a⟩)
    refine out ⟨x,?_,eq⟩
    intro i hi
    by_cases h : i ∈ C.K
    · exact ext ⟨i,h⟩ hi
    · exact C.inactive off x eq i h hi

omit [Fintype V] in
private theorem padding_dec {U F : Type} [Fintype F] (H : Graph (V ⊕ U) F) (W : Finset F)
    (N d μ : ℕ) (target : DecidableEq F) {source : DecidableEq F}
    (ends : ∀ e ∈ W, ∀ x, H.Inc x e → ¬ C.inside x ∧ ¬ Packing.outer P x)
    (sparse : letI := source
              ∀ S : Finset (V ⊕ U), S.card ≤ N * d →
                2 * ((H.inside S ∩ W).card : ℝ) ≤ 0.05 * d * S.card)
    (other : letI := source
             ∀ x, ¬ C.inside x → ¬ Packing.outer P x →
               ((H.star (univ \ W) x).card : ℝ) ≤ d / (100 * μ : ℝ)) :
    letI := target
    Padding C H W N d μ := by
  cases Subsingleton.elim source target
  exact ⟨ends,sparse,other⟩

theorem padding (Q : G.PadGraphs C.pads N d) [dec : DecidableEq (G.padHost C.pads Q).EdgeType]
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (mp : 0 < μ) (large : 100 * μ ≤ d)
    (cap : ∀ i, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card : ℝ) ≤ d / (100 * μ : ℝ)) :
    Padding C (G.padHost C.pads Q) (G.virt C.pads Q) N d μ := by
  refine C.padding_dec (G.padHost C.pads Q) (G.virt C.pads Q) N d μ dec
    ?_ (G.virt_sparse C.pads Q pads) ?_
  · intro e he x inc
    apply (C.pad_inner G x).mp
    have mem := G.virt_ends C.pads Q he
    rcases inc with a | b
    · exact a ▸ mem.1
    · exact b ▸ mem.2
  · intro x off out
    refine G.virt_other C.pads Q mp large ?_ x ((C.pad_inner G x).mpr ⟨off,out⟩)
    intro i y hy
    have away (j : I) (hj : j ∉ C.K) (mem : y ∈ P.part j) : False := by
      have same : i.val = j := P.unique hy mem
      exact hj (same ▸ i.property)
    have eq := G.star_subParts P C.K C.opp y away
    exact (congrArg (fun A : Finset E => (A.card : ℝ)) eq.symm).trans_le (cap i.val y hy)

end MultiTotal.Graph.Grouping
