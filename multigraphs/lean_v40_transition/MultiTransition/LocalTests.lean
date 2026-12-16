import MultiTransition.Reads

/-! Local tests for one choice of temporary factors. A nonempty
cell test has a witness among the incident names. Its other endpoint
determines the cell, so no bound on the number of cells is needed. -/

namespace MultiTotal.Transition

open Finset Division Entry
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {p : ℕ}

private def trial (A : Finset E) (f : Finset E → ℕ) :=
  A.filter fun e => 0 < f {e}

private theorem trial_eq {x : V} {f : Finset E → ℕ} (A : Finset E)
    (q : E → Prop) (h : ∀ S, f S = ((G.star S x).filter q).card) :
    trial A f = (G.star A x).filter q := by
  ext e
  simp only [trial,mem_filter,h,card_pos,Graph.mem_star]
  constructor
  · rintro ⟨ha,t,ht⟩
    obtain ⟨hit,hq⟩ := mem_filter.mp ht
    obtain ⟨one,inc⟩ := G.mem_star.mp hit
    obtain rfl := mem_singleton.mp one
    exact ⟨⟨ha,inc⟩,hq⟩
  · rintro ⟨⟨ha,inc⟩,hq⟩
    exact ⟨ha,e,mem_filter.mpr ⟨G.mem_star.mpr ⟨mem_singleton_self _,inc⟩,hq⟩⟩

private theorem trial_sub {x : V} {f : Finset E → ℕ} (A : Finset E)
    (h : AtVertex G x f) : trial A f ⊆ G.star A x := by
  obtain ⟨q,hq⟩ := h
  rw [trial_eq A q hq]
  exact filter_subset _ _

private def tag (x : V) (i : J) : Bool → CellTest V J
  | true => .group x i
  | false => .into x i

private theorem at_tag (P : Plan G J p) (x : V) (i : J) (b : Bool) :
    AtVertex G x (fun S => P.count S (tag x i b)) := by
  cases b
  · exact at_into P x i
  · exact at_group P x i

variable (P : Plan G J p) (A : Finset E) (x : V)

private def destination (e : E) : Option J :=
  if G.a e = x then P.cell (G.b e) else P.cell (G.a e)

private theorem destination_eq (i : J) (b : Bool) (e : E)
    (he : e ∈ trial A (fun S => P.count S (tag x i b))) :
    destination P x e = some i := by
  obtain ⟨t,ht⟩ := card_pos.mp (mem_filter.mp he).2
  obtain ⟨one,hit⟩ := mem_filter.mp ht
  have eq : t = e := mem_singleton.mp one
  subst t
  have ne := G.ne e
  unfold destination
  cases b <;> simp only [cellMatch,tag,CellTest.forward] at hit <;> split <;> grind

private def indexed (b : Bool) (e : E) : Finset E :=
  match destination P x e with
  | none => ∅
  | some i => trial A (fun S => P.count S (tag x i b))

private theorem indexed_sub (b : Bool) (e : E) : indexed P A x b e ⊆ G.star A x := by
  unfold indexed
  split
  · exact empty_subset _
  · exact trial_sub A (at_tag P x _ b)

variable [DecidableEq E]

def localRow : Finset (Finset E) :=
  {∅, trial A (fun S => (G.star S x).card), trial A (fun S => (P.bag S x).card),
      trial A (fun S => P.count S (.reps x))} ∪
    univ.image (fun i => trial A (fun S => P.cl S x i)) ∪
    (G.star A x).image (indexed P A x true) ∪
    (G.star A x).image (indexed P A x false)

theorem localRow_sub {D : Finset E} (hd : D ∈ localRow P A x) : D ⊆ G.star A x := by
  simp only [localRow,mem_union,mem_insert,mem_singleton,mem_image] at hd
  rcases hd with (((rfl | rfl | rfl | rfl) | ⟨i,_,rfl⟩) | ⟨e,_,rfl⟩) | ⟨e,_,rfl⟩
  · exact empty_subset _
  · exact trial_sub A (at_degree G x)
  · exact trial_sub A (at_bag P x)
  · exact trial_sub A (at_reps P x)
  · exact trial_sub A (at_class P x i)
  · exact indexed_sub P A x true e
  · exact indexed_sub P A x false e

theorem localRow_card : (localRow P A x).card ≤ 4 + p + (G.star A x).card + (G.star A x).card := by
  unfold localRow
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
  refine (card_union_le _ _).trans (Nat.add_le_add card_le_four ?_)
  exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])

private theorem tag_mem (i : J) (b : Bool) :
    trial A (fun S => P.count S (tag x i b)) ∈ localRow P A x := by
  rcases eq_empty_or_nonempty (trial A (fun S => P.count S (tag x i b))) with eq | ⟨e,he⟩
  · rw [eq]
    simp [localRow]
  have atx := trial_sub A (at_tag P x i b) he
  have mem : trial A (fun S => P.count S (tag x i b)) ∈ (G.star A x).image (indexed P A x b) :=
    mem_image.mpr ⟨e,atx,by rw [indexed,destination_eq P A x i b e he]⟩
  cases b
  · exact mem_union_right _ mem
  · exact mem_union_left _ (mem_union_right _ mem)

variable [Fintype V]

def localTests := univ.biUnion fun y => localRow P A y

private theorem read_trial {f : Finset E → ℕ} (loc : AtVertex G x f)
    (hf : trial A f ∈ localRow P A x) : Reads A (localTests P A) f := by
  refine ⟨trial A f,mem_biUnion.mpr ⟨x,mem_univ _,hf⟩,?_⟩
  obtain ⟨q,h⟩ := loc
  intro B sub
  rw [trial_eq A q h,h]
  apply congrArg Finset.card
  ext e
  simp only [mem_inter,mem_filter,Graph.mem_star]
  exact ⟨fun h => ⟨⟨⟨sub h.1.1,h.1.2⟩,h.2⟩,h.1.1⟩,fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩

theorem local_stars : Stars P A (localTests P A) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro y _ i
    apply read_trial P A y (at_class P y i)
    exact mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
  · intro y _
    exact read_trial P A y (at_bag P y) (by simp [localRow])
  · intro y
    exact read_trial P A y (at_degree G y) (by simp [localRow])
  · intro y _
    exact read_trial P A y (at_reps P y) (by simp [localRow])
  · intro y _ i
    exact read_trial P A y (at_group P y i) (tag_mem P A y i true)
  · intro y _ i
    exact read_trial P A y (at_into P y i) (tag_mem P A y i false)

end
end MultiTotal.Transition
