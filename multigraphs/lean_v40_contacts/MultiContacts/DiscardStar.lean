import MultiContacts.Discard
import MultiContacts.DiscardNames
import MultiOdd.Away

/-! Discarding padding isolates its auxiliary vertices. At other
original vertices the full remaining star is unchanged, so any
lower bound on names avoiding a given core is preserved. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem avoid_eq {X F : Type} [Fintype F] [DecidableEq F] (G : Graph X F)
    {D L : Finset F} {x : X} (eq : G.star D x = G.star L x) (S : Finset X) :
    Odd.away G S x ∩ D = Odd.away G S x ∩ L := by
  ext e
  have he := Finset.ext_iff.mp eq e
  simp only [Odd.away,Graph.mem_star,mem_inter] at he ⊢
  tauto

variable {V E I J K : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d r : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "M" => expanded C G Q
local notation "v" => orig C G N d

variable (W : K → Finset ↥(vertices C G N d))
    [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E))

local notation "L" => Residual.left C G Q Y₂
local notation "D" => discard C G Q W Y₂

set_option maxHeartbeats 350000 in
theorem discard_aux (i : C.K) (hi : Dropped C G W i)
    (x : ↥T) (hx : x ∈ padRegion C G N d i) (off : ∀ y, v y ≠ x) :
    (M).star D x = ∅ := by
  rw [discard_selected C G Q W Y₂ i hi x hx]
  refine eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨hit,inc⟩ := (M).mem_star.mp he
  obtain ⟨y,eq⟩ := base_endpoint C G Q x (mem_inter.mp hit).1 inc
  exact off y eq

set_option maxHeartbeats 350000 in
theorem discard_star (x : V) (away : ∀ i, Dropped C G W i → x ∉ P.part i.val) :
    (M).star D (v x) = (M).star L (v x) := by
  refine Subset.antisymm (filter_subset_filter _ (discard_sub C G Q W Y₂)) ?_
  intro e he
  obtain ⟨left,inc⟩ := (M).mem_star.mp he
  refine (M).mem_star.mpr ⟨?_,inc⟩
  rcases names_orig C G Q x (mem_sdiff.mp left).1 inc with old | virt
  · exact discard_original C G Q W Y₂ (mem_inter.mpr ⟨old,left⟩)
  obtain ⟨i,a,b⟩ := virtual_location C G Q e virt
  have mem : v x ∈ padRegion C G N d i := by
    rcases inc with eq | eq
    · exact eq ▸ a
    · exact eq ▸ b
  have no : ¬ Dropped C G W i := fun hi => away i hi ((orig_padRegion C G i x).mp mem)
  have inside := virtual_internal C G Q i (v x) mem ((M).mem_star.mpr ⟨virt,inc⟩)
  exact discard_inside C G Q W Y₂ i no (mem_inter.mpr ⟨inside,left⟩)

theorem discard_away (x : V) (away : ∀ i, Dropped C G W i → x ∉ P.part i.val)
    (S : Finset ↥T) :
    Odd.away M S (v x) ∩ D = Odd.away M S (v x) ∩ L :=
  avoid_eq M (discard_star C G Q W Y₂ x away) S

theorem discard_exterior (x : V) (hx : P.exterior x) :
    (M).star D (v x) = (M).star L (v x) :=
  discard_star C G Q W Y₂ x fun i _ => hx i.val

theorem discard_paired (j : I) (pair : P.opposite j ≠ j) (x : V) (hx : x ∈ P.part j) :
    (M).star D (v x) = (M).star L (v x) := by
  apply discard_star C G Q W Y₂ x
  intro i hi h
  have fixed : P.opposite i.val = i.val := congrArg Subtype.val hi.1
  exact pair (P.unique h hx ▸ fixed)

theorem discard_grouped (j : I) (grouped : j ∉ C.K) (x : V) (hx : x ∈ P.part j) :
    (M).star D (v x) = (M).star L (v x) :=
  discard_star C G Q W Y₂ x fun i _ h => grouped (P.unique h hx ▸ i.property)

end
end MultiTotal.Contacts
