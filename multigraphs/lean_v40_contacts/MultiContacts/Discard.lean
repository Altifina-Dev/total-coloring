import MultiContacts.VirtualRegion
import MultiResidual.Allowed

/-! Discard the padding of the chosen ordinary parts. Keep the
original names even when they touch a discarded part. The other
names include the auxiliary port matching as well as virtual edges. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J K : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d r : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "A" => reserved C G Q (base C G Q)

variable (W : K → Finset ↥(vertices C G N d))

def Dropped (i : C.K) : Prop :=
  C.pads.opposite i = i ∧ ∃ l, W l = (P.part i.val).map v

variable [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E))

local notation "L" => Residual.left C G Q Y₂

def discard : Finset (M).EdgeType :=
  (L).filter fun e => e ∈ A ∨ ∀ i, Dropped C G W i →
    (M).a e ∉ padRegion C G N d i ∧ (M).b e ∉ padRegion C G N d i

local notation "D" => discard C G Q W Y₂

theorem mem_discard (e : (M).EdgeType) :
    e ∈ D ↔ e ∈ L ∧ (e ∈ A ∨ ∀ i, Dropped C G W i →
      (M).a e ∉ padRegion C G N d i ∧ (M).b e ∉ padRegion C G N d i) :=
  mem_filter

theorem discard_sub : D ⊆ L := filter_subset _ _

theorem discard_original : A ∩ L ⊆ D := by
  intro e he
  obtain ⟨old,left⟩ := mem_inter.mp he
  exact (mem_discard C G Q W Y₂ e).mpr ⟨left,.inl old⟩

theorem discard_inside (i : C.K) (hi : ¬ Dropped C G W i) :
    (M).inside (padRegion C G N d i) ∩ L ⊆ D := by
  intro e he
  obtain ⟨inside,left⟩ := mem_inter.mp he
  simp only [Graph.inside,mem_filter,mem_univ,true_and] at inside
  obtain ⟨a,b⟩ := inside
  refine (mem_discard C G Q W Y₂ e).mpr ⟨left,.inr fun j hj => ?_⟩
  have ne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
  have sep := disjoint_left.mp (padRegion_disjoint C G (N := N) (d := d) ne)
  exact ⟨sep a,sep b⟩

theorem discard_keep (i : C.K) (hi : ¬ Dropped C G W i) :
    (M).inside (padRegion C G N d i) ∩ Regions.virtualNames C G Q ∩ L ⊆ D := by
  intro e he
  obtain ⟨hit,left⟩ := mem_inter.mp he
  exact discard_inside C G Q W Y₂ i hi (mem_inter.mpr ⟨(mem_inter.mp hit).1,left⟩)

theorem discard_selected (i : C.K) (hi : Dropped C G W i)
    (x : ↥T) (hx : x ∈ padRegion C G N d i) :
    (M).star D x = (M).star (A ∩ L) x := by
  ext e
  rw [Graph.mem_star,Graph.mem_star]
  constructor
  · rintro ⟨he,inc⟩
    obtain ⟨left,stay⟩ := (mem_discard C G Q W Y₂ e).mp he
    refine ⟨mem_inter.mpr ⟨stay.resolve_right ?_,left⟩,inc⟩
    intro all
    obtain ⟨a,b⟩ := all i hi
    rcases inc with eq | eq
    · exact a (eq.symm ▸ hx)
    · exact b (eq.symm ▸ hx)
  · exact fun h => ⟨discard_original C G Q W Y₂ h.1,h.2⟩

end
end MultiTotal.Contacts
