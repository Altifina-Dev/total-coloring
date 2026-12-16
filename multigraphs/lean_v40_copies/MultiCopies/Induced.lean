import MultiCopies.BaseCounts
import MultiCopies.Plan
import MultiFactors.Track

/-! The induced mass discrepancy of a union of slices is the sum of
the corresponding signed discrepancies. Each projected slice is small
enough for the original bound. -/

namespace MultiTotal.Layers

open Finset Division Factor TotalColoring.Split
open scoped Classical

variable {V E K F J C : Type} {G : Graph V E} {p : ℕ} [Fintype K]

theorem mass_copies (G : Graph V E) (H : Graph (K × V) F) (A : Finset E)
    (S : Finset (K × V)) :
    mass (copies K F A) (inSet (graph G H) S) = ∑ k, mass A (inSet G (slice S k)) := by
  let tag : (K × E) ⊕ F → K := fun e => ((graph G H).a e).1
  let L := Factor.part (graph G H) (copies K F A) S
  have eq (k : K) : L.filter (fun e => tag e = k) =
      (Factor.part G A (slice S k)).map (edge F k) := by
    ext e
    rcases e with ⟨l,e⟩ | f
    · by_cases h : l = k
      · simp [L,Factor.part,tag,inSet,h]
      · simp [L,Factor.part,tag,inSet,h,Ne.symm h]
    · simp [L,Factor.part]
  simp only [mass_part,← Nat.cast_sum]
  apply congrArg Nat.cast
  simpa only [eq,card_map,mem_univ,filter_true] using
    (sum_card_fiberwise_eq_card_filter L univ tag).symm

variable {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)

local notation "D" => (frame T H real lab virt)

theorem frame_induced {A : Finset E} {d : ℕ} {e : ℝ}
    (h : ∀ S ⊆ P.X, S.card ≤ T.n →
      |mass A (inSet G S)/d - mass T.A (inSet G S)/T.D| ≤ e*S.card) :
    ∀ S ⊆ (plan P H real lab).X, S.card ≤ (D).n →
      |mass (copies K F A) (inSet (graph G H) S)/d -
        mass (D).A (inSet (graph G H) S)/(D).D| ≤ e*S.card := by
  intro S sub small
  change |mass (copies K F A) (inSet (graph G H) S)/d -
    mass (copies K F T.A) (inSet (graph G H) S)/T.D| ≤ e*S.card
  rw [mass_copies,mass_copies,Finset.sum_div,Finset.sum_div,← sum_sub_distrib,
    slice_card_sum S,Nat.cast_sum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k _ => h (slice S k) ?_ ((slice_card_le S k).trans small)
  intro x hx
  exact (plan_X P H real lab k x).mp (sub ((mem_slice S k x).mp hx))

end MultiTotal.Layers
