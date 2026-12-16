import MultiPrepare.Ready
import MultiPrepare.Original
import MultiPrepare.Tests

/-! Regular vertices are tested from two viewpoints. A center in the
auxiliary graph tests its whole regular neighborhood. An individual
original vertex of a core also tests its own projected neighbors. -/

namespace MultiTotal.Graph.Setup

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open Division Division.Frame

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

open Prepare TotalColoring.EvenHost
variable (R : Setup B S p) {N : ℕ}

def originals := univ.image (orig B R.regularSet)
def neighborhoods := preTests (S.graph B) R.regularSet R.originals

theorem original_size (reg : ∀ x, G.deg x = d) :
    ∀ T ∈ R.originals, T ⊆ R.regularSet ∧ T.card ≤ d := by
  intro T ht
  obtain ⟨y,_,rfl⟩ := mem_image.mp ht
  exact ⟨orig_sub B _ y,orig_card B _ reg y⟩

theorem original_readers (reg : ∀ x, G.deg x = d) :
    ∀ x, (R.originals.filter fun T => x ∈ T).card ≤ d :=
  orig_readers B R.regularSet R.regular_iff reg

theorem tests [Fintype F] (reg : ∀ x, G.deg x = d) (hm : H.mu ≤ μ)
    (small : 8*θ ≤ 1) (dp : 2 ≤ d) (np : 1 ≤ N) (sz : R.frame.n = N*d) :
    R.frame.Tests 2 N R.neighborhoods ∅ ∅ :=
  preTests_frame (S.graph B) R.regularSet R.originals R.frame rfl (R.degree_le small)
    (R.bundle_le hm) dp np sz (R.original_size reg) (R.original_readers reg)

theorem tests_small (reg : ∀ x, G.deg x = d) (small : 8*θ ≤ 1) :
    ∀ T ∈ R.neighborhoods, T ⊆ R.regularSet ∧ T.card ≤ d :=
  preTests_small (S.graph B) R.regularSet R.originals (R.degree_le small) (R.original_size reg)

theorem sample_tests (reg : ∀ x, G.deg x = d) (small : 8*θ ≤ 1) (np : 1 ≤ N)
    (Z : Finset (Finset (B.Point U))) (large : ∀ T ∈ Z, (T.card:ℝ) ≤ 2001*N*d)
    (load : ∀ x, (Z.filter fun T => x ∈ T).card ≤ 2*d) :
    (∀ T ∈ R.neighborhoods ∪ Z, (T.card:ℝ) ≤ 2001*N*d) ∧
    ∀ x, ((R.neighborhoods ∪ Z).filter fun T => x ∈ T).card ≤ 4*d :=
  preTests_sample (S.graph B) R.regularSet R.originals (R.degree_le small) np
    (R.original_size reg) (R.original_readers reg) Z large load

theorem aux_mem (x : B.Point U) : nbr (S.graph B) R.regularSet x ∈ R.neighborhoods :=
  nbr_mem_preTests _ _ _ _

theorem old_mem (x : V) : orig B R.regularSet x ∈ R.neighborhoods :=
  old_preTests _ _ R.originals (mem_image.mpr ⟨x,mem_univ _,rfl⟩)

end
end MultiTotal.Graph.Setup
