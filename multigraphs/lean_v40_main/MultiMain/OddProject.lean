import MultiMain.RestrictFirst
import MultiTotalNext.RoundHost

/-! Return from the doubled host to one layer in odd degree.
Horizontal pairs retain the capacity given by their surviving names.
At x a new miss can only come from the unique vertical name at x.
A newly inserted virtual pair always lies in one layer. -/

namespace MultiTotal.Stage

open Finset Graph Factor TotalColoring.Split
open TotalColoring.Round TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E I : Type} {d n r : ℕ} (G : Graph V E) (C : Finset (DoubleEdge V E))
    {L Z : I → Finset V} {M : Fin r → SimpleGraph (V × Bool)}

def oddLayer (b : Bool) (J : SimpleGraph (V × Bool)) : SimpleGraph V where
  Adj x y := J.Adj (x,b) (y,b)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.ne rfl

private theorem odd_mem_bundle {W F : Type} [Fintype F] {H : Graph W F}
    {x y : W} {e : F} : e ∈ H.bundle x y ↔ x ≠ y ∧ H.Inc x e ∧ H.Inc y e := by
  rw [bundle, mem_filter, and_iff_right (mem_univ _)]

private theorem vertical {x y : V} {b c : Bool} (ne : b ≠ c) {e : ↥C}
    (h : e ∈ ((doubleHost G).spanning C).bundle (x,b) (y,c)) :
    e.val = .inr x ∧ x = y := by
  obtain ⟨_,u,v⟩ := odd_mem_bundle.mp h
  change (doubleHost G).Inc (x,b) e.val at u
  change (doubleHost G).Inc (y,c) e.val at v
  rcases e with ⟨⟨f,i⟩ | z, he⟩
  · have a := ((inc_layer G x b i f).mp u).2
    have d := ((inc_layer G y c i f).mp v).2
    exact (ne (a.symm.trans d)).elim
  · have a := (inc_join G x b z).mp u
    have d := (inc_join G y c z).mp v
    exact ⟨congrArg Sum.inr a,a.symm.trans d⟩

private theorem odd_miss (b : Bool)
    (cap : ∀ u v : V × Bool, u.2 ≠ v.2 →
      times M u v ≤ (((doubleHost G).spanning C).bundle u v).card) (x : V) :
    ∃ w : ℕ, requests (oddLayer b ∘ M) x = requests M (x,b) + w ∧
      w ≤ 1 ∧ (Sum.inr x ∉ C → w = 0) := by
  let old := univ.filter fun k => free (M k) (x,b)
  let now := univ.filter fun k => free ((oddLayer b ∘ M) k) x
  have sub : old ⊆ now := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, fun y => (mem_filter.mp hk).2 (y,b)⟩
  have extra (k) (hk : k ∈ now \ old) : (M k).Adj (x,b) (x,!b) := by
    obtain ⟨miss,used⟩ := mem_sdiff.mp hk
    have no : ¬ free (M k) (x,b) := fun h => used (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨⟨y,c⟩,h⟩ := not_forall.mp no
    have hit := not_not.mp h
    have ne : b ≠ c := by
      rintro rfl
      exact (mem_filter.mp miss).2 y hit
    have pos : 0 < times M (x,b) (y,c) :=
      card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
    obtain ⟨e,he⟩ := card_pos.mp (pos.trans_le (cap _ _ ne))
    have same := (vertical G C ne he).2
    have bit : c = !b := by cases b <;> cases c <;> simp at ne ⊢
    rw [← same, bit] at hit
    exact hit
  have ne : b ≠ !b := by cases b <;> decide
  have le : (now \ old).card ≤ (((doubleHost G).spanning C).bundle (x,b) (x,!b)).card := by
    refine le_trans (card_le_card ?_) (cap _ _ ne)
    exact fun k hk => mem_filter.mpr ⟨mem_univ _,extra k hk⟩
  refine ⟨(now \ old).card,?_,le.trans (card_le_one.mpr ?_),?_⟩
  · change now.card = old.card + (now \ old).card
    rw [add_comm, card_sdiff_add_card_eq_card sub]
  · intro e he f hf
    exact Subtype.ext ((vertical G C ne he).1.trans (vertical G C ne hf).1.symm)
  · intro absent
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨e,he⟩ := card_pos.mp (pos.trans_le le)
    exact absent ((vertical G C ne he).1 ▸ e.property)

variable [Fintype V] [Fintype E]

private theorem odd_pair {u v : V × Bool}
    (h : NewPair ((doubleHost G).view univ)
      (fun z : Bool × I => L z.2 ×ˢ {z.1}) (fun z => Z z.2 ×ˢ {z.1}) u v) :
    u.2 = v.2 ∧ NewPair (G.view univ) L Z u.1 v.1 := by
  obtain ⟨avoid,i,hit⟩ := h
  simp only [mem_product,mem_singleton] at hit
  have eq : u.2 = v.2 := by grind
  refine ⟨eq,?_,i.2,by tauto⟩
  rintro ⟨e,_,he⟩
  refine avoid ⟨.inl (e,u.2),mem_univ _,?_⟩
  change ((G.a e,u.2) = u ∧ (G.b e,u.2) = v) ∨ ((G.a e,u.2) = v ∧ (G.b e,u.2) = u)
  unfold Joins at he
  simp only [Prod.ext_iff]
  tauto

variable [DecidableEq V] [DecidableEq E]

omit [Fintype V] in
theorem odd_capacity (b : Bool) (x y : V) :
    (((doubleHost G).spanning C).bundle (x,b) (y,b)).card ≤
      ((G.spanning (layerPart C b)).bundle x y).card := by
  let f (z : ↥(layerPart C b)) : ↥C := ⟨.inl (z.val,b),(mem_filter.mp z.property).2⟩
  refine le_trans (card_le_card ?_) (card_image_le (f := f))
  rintro ⟨⟨e,i⟩ | z, he⟩ h
  · obtain ⟨ne,u,v⟩ := odd_mem_bundle.mp h
    obtain ⟨hu, eq⟩ := (inc_layer G x b i e).mp u
    have hv := ((inc_layer G y b i e).mp v).1
    subst i
    have key : e ∈ layerPart C b := mem_filter.mpr ⟨mem_univ _, he⟩
    exact mem_image.mpr ⟨⟨e,key⟩,odd_mem_bundle.mpr ⟨fun h => ne (by rw [h]),hu,hv⟩,rfl⟩
  · obtain ⟨ne,u,v⟩ := odd_mem_bundle.mp h
    have eq := ((inc_join G x b z).mp u).symm.trans ((inc_join G y b z).mp v)
    exact (ne (by rw [eq])).elim

private theorem odd_added (b : Bool) (x : V) :
    added ((G.spanning (layerPart C b)).view univ) (oddLayer b ∘ M) x ≤
      added (((doubleHost G).spanning C).view univ) M (x,b) := by
  let H := (doubleHost G).spanning C
  let K := G.spanning (layerPart C b)
  unfold added TotalColoring.Restore.excess
  apply card_le_card_of_injOn (fun y => (y,b))
  · intro y hy
    obtain ⟨used,extra⟩ := mem_sdiff.mp hy
    obtain ⟨k,edge⟩ := ((selected (oddLayer b ∘ M)).mem_neighborFinset x y).mp used
    refine mem_sdiff.mpr ⟨((selected M).mem_neighborFinset _ _).mpr ⟨k,edge⟩,?_⟩
    intro hit
    have adj := ((H.view univ).mem_neighborFinset _ _).mp hit
    have pos : 0 < (H.bundle (x,b) (y,b)).card := by
      have ne := adj.ne
      obtain ⟨e,_,hj⟩ := adj
      refine card_pos.mpr ⟨e,odd_mem_bundle.mpr ⟨ne,?_⟩⟩
      unfold Joins at hj
      unfold Inc
      tauto
    exact extra (((K.view univ).mem_neighborFinset _ _).mpr
      (bundle_edge x y (pos.trans_le (odd_capacity G C b x y))))
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq

theorem restrict_odd (b : Bool)
    (thin : ∀ j, Thin (M j))
    (pairs : ∀ x y, times M x y ≤ (((doubleHost G).spanning C).bundle x y).card ∨
      (times M x y ≤ 1 ∧ NewPair ((doubleHost G).view univ)
        (fun z : Bool × I => L z.2 ×ˢ {z.1}) (fun z => Z z.2 ×ˢ {z.1}) x y))
    (load : ∀ x, (added (((doubleHost G).spanning C).view univ) M x : ℝ) ≤ n * (3 * err d)) :
    ∃ (U : Fin r → SimpleGraph V) (w : V → ℕ), (∀ j, Thin (U j)) ∧
      (∀ x y, times U x y ≤ ((G.spanning (layerPart C b)).bundle x y).card ∨
        (times U x y ≤ 1 ∧ NewPair (G.view univ) L Z x y)) ∧
      (∀ x, (added ((G.spanning (layerPart C b)).view univ) U x : ℝ) ≤ n * (3 * err d)) ∧
      ∀ x, requests U x = requests M (x,b) + w x ∧ w x ≤ 1 ∧ (Sum.inr x ∉ C → w x = 0) := by
  have cap (u v : V × Bool) (ne : u.2 ≠ v.2) :
      times M u v ≤ (((doubleHost G).spanning C).bundle u v).card :=
    (pairs u v).resolve_right (fun k => ne (odd_pair G k.2).1)
  choose w hw using odd_miss G C (M := M) b cap
  refine ⟨oddLayer b ∘ M,w,?_,?_,?_,hw⟩
  · exact fun j x y z hy hz => congrArg Prod.fst (thin j (x,b) (y,b) (z,b) hy hz)
  · intro x y
    change times M (x,b) (y,b) ≤ _ ∨ (times M (x,b) (y,b) ≤ 1 ∧ _)
    rcases pairs (x,b) (y,b) with old | ⟨one,new⟩
    · exact .inl (old.trans (odd_capacity G C b x y))
    · exact .inr ⟨one,(odd_pair G new).2⟩
  · exact fun x => (Nat.cast_le.mpr (odd_added G C (M := M) b x)).trans (load (x,b))

end
end MultiTotal.Stage
