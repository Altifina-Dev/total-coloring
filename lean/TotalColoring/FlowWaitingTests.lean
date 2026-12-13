import TotalColoring.Holders

/-! Restrict the waiting tests to real sites that have no tentative
color. This only removes sites and decreases their reader counts. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

open Selection

variable {V C I : Type} {n : ℕ} (S : Finset V)
    (ends : C → Finset V) (Y : I → Finset (Site V C n))

def waitingTests (i : I) := (Y i).filter fun p =>
  ∃ v ∈ S, p = Sum.inl v ∧ ∀ c, v ∉ ends c

theorem waitingTests_sub (i : I) : waitingTests S ends Y i ⊆ Y i :=
  filter_subset _ _

theorem waitingTests_readers [Fintype I] [DecidableEq (Site V C n)] (v : Site V C n) :
    (readers univ (waitingTests S ends Y) v).card ≤ (readers univ Y v).card := by
  apply card_le_card
  intro i hi
  obtain ⟨all, hit⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨all, waitingTests_sub S ends Y i hit⟩

theorem waitingTests_map {Z : Type} (j : Z ↪ V) (i : I) (Y₀ : Finset Z)
    (incl : ∀ x ∈ Y₀, j x ∈ S)
    (eq : Y i = Y₀.map (j.trans (embed V C (Route V n)))) :
    waitingTests S ends Y i =
      (Y₀.filter fun x => ∀ c, j x ∉ ends c).map (j.trans (embed V C (Route V n))) := by
  ext p
  rw [waitingTests, eq]
  constructor
  · intro hp
    obtain ⟨hit, v, _, same, out⟩ := mem_filter.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hit
    have e : j x = v := Sum.inl.inj same
    exact mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, e.symm ▸ out⟩, rfl⟩
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
    obtain ⟨inside, out⟩ := mem_filter.mp hx
    exact mem_filter.mpr
      ⟨mem_map.mpr ⟨x, inside, rfl⟩, j x, incl x inside, rfl, out⟩

end
end TotalColoring.Oriented.System
