import MultiPrepare.Neighbors
import MultiPrepare.Partner
import MultiPrepare.Sample

/-! The second matching covers precisely the missed vertices with
many regular neighbors and a disjoint set of sampled partners. -/

namespace MultiTotal.Prepare

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (R : Finset V) {d N μ : ℕ}

structure Second (M : Finset E) (X : Finset V) (T : Finset (Finset V)) (N d : ℕ)
    (B : Finset E) (Z : Finset V) : Prop where
  thin : G.Matching B
  dis : Disjoint M B
  sub : Z ⊆ R \ X
  deg : ∀ x, (G.star B x).card = if x ∈ many G R d X ∪ Z then 1 else 0
  ends : ∀ e ∈ B, (G.a e ∈ many G R d X ∧ G.b e ∈ Z) ∨
    (G.b e ∈ many G R d X ∧ G.a e ∈ Z)
  pad : ∀ S ∈ T, ((Z ∩ S).card:ℝ) ≤ 2002*N*scale d
  few : ∀ S ∈ T, S.card ≤ d → ((Z ∩ S).card:ℝ) ≤ 2*scale d

theorem second (N μ : ℕ) (np : 1 ≤ N) (mp : 1 ≤ μ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (G : Graph V E) (R X : Finset V) (M : Finset E) (T : Finset (Finset V)),
      X ⊆ R → (∀ x ∈ X, G.star M x = ∅) →
      (∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ μ) →
      (∀ x, ((X ∩ nbr G R x).card:ℝ) ≤ 18*error d) →
      (∀ x, nbr G R x ∈ T) →
      (∀ S ∈ T, (S.card:ℝ) ≤ 2001*N*d) →
      (∀ x, (T.filter fun S => x ∈ S).card ≤ 4*d) →
      ∃ B Z, Second G R M X T N d B Z := by
  obtain ⟨d₀,ok⟩ := sample N μ np mp
  refine ⟨d₀+1,?_⟩
  intro d hd V E _ _ _ G R X M T sub miss mult few tests size count
  have dp : 0 < d := by omega
  obtain ⟨W,hw⟩ := ok d (by omega) T size count
  have small (x : V) : Extraction.degreeTo (G.view univ) X x ≤ 18*error d := by
    rw [nbr_count G R sub]
    exact few x
  have room (x : V) (hx : x ∈ many G R d X) :
      2*(18*error d) ≤ Extraction.degreeTo (G.view univ) (W ∩ R) x := by
    have e : (W ∩ R) ∩ nbr G R x = W ∩ nbr G R x := by
      ext y
      simp only [mem_inter,mem_nbr]
      tauto
    rw [nbr_count G R inter_subset_right,e]
    linarith only [(hw _ (tests x)).2.2 (many_nbr G R sub mult hx)]
  have pos : 0 < 18*error d := by unfold error; positivity
  obtain ⟨B,Z,thin,dis,hz,deg,ends⟩ :=
    second_matching G (filter_subset _ _) miss pos small room
  have mono (S) : ((Z ∩ S).card:ℝ) ≤ (W ∩ S).card :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter
      (hz.trans (sdiff_subset.trans inter_subset_left)) Subset.rfl))
  exact ⟨B,Z,thin,dis,hz.trans (sdiff_subset_sdiff_left X inter_subset_right),deg,ends,
    fun S h => (mono S).trans (hw S h).1,
    fun S h le => (mono S).trans ((hw S h).2.1 le)⟩

end
end MultiTotal.Prepare
