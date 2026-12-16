import MultiTotalNext.PadUnion
import TotalColoring.RestoreCopies

/-! Degree restoration by 2d copies in Lemma 7.6. The cyclic matchings
use the construction of v66 RestoreCopies. Each copy keeps its complete
set of old edge names, including all parallel copies. -/

namespace MultiTotal.Graph

open Finset SimpleGraph TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E : Type}

def repeated (I : Type) (G : Graph V E) : Graph (I × V) (I × E) where
  a z := (z.1,G.a z.2)
  b z := (z.1,G.b z.2)
  ne z h := G.ne z.2 (congrArg Prod.snd h)

section Repeated
variable {I : Type} [Fintype I] [Fintype E] (G : Graph V E)

theorem repeated_deg (i : I) (x : V) : (repeated I G).deg (i,x) = G.deg x := by
  let f : E ↪ I × E := ⟨fun e => (i,e),fun _ _ h => congrArg Prod.snd h⟩
  have eq : (repeated I G).star univ (i,x) = (G.star univ x).map f := by
    ext ⟨j,e⟩
    rw [mem_map]
    constructor
    · intro he
      have h := ((repeated I G).mem_star.mp he).2
      simp only [repeated,Inc,Prod.mk.injEq] at h
      refine ⟨e,G.mem_star.mpr ⟨mem_univ _,?_⟩,Prod.ext (show i = j by grind) rfl⟩
      unfold Inc
      tauto
    · rintro ⟨z,hz,h⟩
      change (i,z) = (j,e) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simpa only [mem_star, mem_univ, true_and, Inc, repeated, Prod.mk.injEq] using hz
  rw [deg,eq,card_map]
  rfl

omit [Fintype I] in
private theorem rep_mem {x y : V} {e : E} : e ∈ G.bundle x y ↔
    x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [bundle,mem_filter,and_iff_right (mem_univ _)]

theorem repeated_bundle (x y : I × V) :
    ((repeated I G).bundle x y).card ≤ (G.bundle x.2 y.2).card := by
  have info {e : I × E} (he : e ∈ (repeated I G).bundle x y) :
      e.1 = x.1 ∧ e.2 ∈ G.bundle x.2 y.2 := by
    obtain ⟨ne,hx,hy⟩ := ((repeated I G).rep_mem).mp he
    simp only [repeated,Inc,Prod.ext_iff] at hx hy
    refine ⟨by tauto, mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩⟩
    · intro h
      exact ne (Prod.ext (by grind) h)
    · unfold Inc; tauto
    · unfold Inc; tauto
  exact card_le_card_of_injOn Prod.snd (fun _ he => (info he).2)
    fun _ he _ hf eq => Prod.ext ((info he).1.trans (info hf).1.symm) eq

theorem repeated_separate {x y : I × V} (ne : x.1 ≠ y.1) :
    (repeated I G).bundle x y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨_,hx,hy⟩ := ((repeated I G).rep_mem).mp he
  simp only [repeated,Inc,Prod.ext_iff] at hx hy
  grind

variable [Fintype V]

theorem repeated_mu {t : ℕ} (hm : G.mu ≤ t) : (repeated I G).mu ≤ t :=
  Finset.sup_le fun x _ => Finset.sup_le fun y _ =>
    (G.repeated_bundle x y).trans ((G.bundle_le x.2 y.2).trans hm)

def sliceAt (S : Finset (I × V)) (i : I) := univ.filter fun x => (i,x) ∈ S

omit [Fintype E] in
theorem slice_total (S : Finset (I × V)) : ∑ i, (sliceAt S i).card = S.card := by
  simp only [sliceAt,card_filter]
  have h : ∑ z : I × V, (if z ∈ S then 1 else 0 : ℕ) = S.card := by simp
  rw [Fintype.sum_prod_type] at h
  exact h

theorem repeated_inside (S : Finset (I × V)) :
    ((repeated I G).inside S).card = ∑ i, (G.inside (sliceAt S i)).card := by
  rw [inside,card_filter,Fintype.sum_prod_type]
  simp only [inside,card_filter,repeated,sliceAt,mem_filter,mem_univ,true_and]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    split
    · exact ite_eq_left (by assumption)
    · exact ite_eq_right (by assumption)

end Repeated

variable {d : ℕ} [NeZero d] (q : V → ℕ)

def joins : SimpleGraph (Copies d × V) where
  Adj u v := u.2 = v.2 ∧ u.1.1 ≠ v.1.1 ∧ (u.1.2 + v.1.2).val < q u.2
  symm.symm u v h := ⟨h.1.symm,h.2.1.symm,by rw [add_comm,← h.1]; exact h.2.2⟩
  loopless.irrefl _ h := h.2.1 rfl

theorem joins_deg [Fintype V] (low : ∀ x, q x ≤ d) (i : Copies d) (x : V) :
    (simpleNames (joins (d := d) q)).deg (i,x) = q x := by
  let f (k : Fin (q x)) : Copies d × V := ((!i.1, Fin.castLE (low x) k - i.2),x)
  have inj : Function.Injective f := by
    intro k l e
    apply Fin.castLE_injective (low x)
    exact sub_left_inj.mp (congrArg (fun z : Copies d × V => z.1.2) e)
  have eq : (joins (d := d) q).neighborFinset (i,x) = univ.image f := by
    ext ⟨⟨b,j⟩,y⟩
    rw [mem_neighborFinset]
    change (x=y ∧ i.1 ≠ b ∧ (i.2+j).val < q x) ↔ _
    constructor
    · rintro ⟨rfl,ne,h⟩
      have bit : (!i.1) = b := by cases b <;> cases hi : i.1 <;> simp_all
      refine mem_image.mpr ⟨⟨(i.2+j).val,h⟩,mem_univ _,?_⟩
      change ((!i.1,(i.2+j)-i.2),x) = _
      rw [bit,add_sub_cancel_left]
    · intro h
      obtain ⟨k,_,e⟩ := mem_image.mp h
      have bit : (!i.1) = b := congrArg (fun z : Copies d × V => z.1.1) e
      have val : Fin.castLE (low x) k - i.2 = j := congrArg (fun z : Copies d × V => z.1.2) e
      refine ⟨congrArg Prod.snd e,?_,?_⟩
      · rw [← bit]
        cases i.1 <;> decide
      · rw [← val,add_comm,sub_add_cancel]
        exact k.isLt
  rw [simpleNames_deg,← card_neighborFinset_eq_degree,eq,card_image_of_injective _ inj,
    card_univ,Fintype.card_fin]

end
end MultiTotal.Graph
