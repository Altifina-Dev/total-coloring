import MultiTrade.Choose
import MultiTrade.Switch

/-!
# Eligible edges at a dominated bipartite core

The two edge sets can already exclude absorbed vertices. Properness
makes the projection from edge names to colors injective on their
common star. At the second shore a covered vertex can exclude two
different colors because there can be two parallel edges.
-/

namespace MultiTotal.Trade

open Finset
open scoped Classical

variable {V E L : Type} (G : Graph V E) (M : G.Painting L)
    (A B : Finset V) (x : V)

def Bad (c d : L) : Prop :=
  (∃ y ∈ A, ∃ e, G.Inc x e ∧ G.Inc y e ∧ M.color e = c ∧ M.hit d y) ∨
  (∃ z ∈ B, ∃ e, G.Inc x e ∧ G.Inc z e ∧ M.color e = d ∧ M.hit c z)

private theorem other {y z : V} {e : E} (hx : G.Inc x e) (hy : G.Inc y e)
    (hz : G.Inc z e) (xy : x ≠ y) (xz : x ≠ z) : y = z := by
  unfold Graph.Inc at hx hy hz
  grind

variable [DecidableEq L] [Fintype E] (late : Finset L) (F H : Finset E)
    {u v a k : ℕ}

theorem bad_bound (xa : x ∉ A) (xb : x ∉ B)
    (first : ∀ e ∈ F, G.Inc x e ∧ M.color e ∈ late ∧
      ∃ y ∈ A, G.Inc y e ∧ (late.filter (fun c => M.hit c y)).card ≤ u)
    (second : ∀ e ∈ H, G.Inc x e ∧ M.color e ∈ late ∧ ∃ y ∈ B, G.Inc y e)
    (mult : ∀ y ∈ B, (G.bundle x y).card ≤ 2)
    (covered : ∀ c ∈ late, M.coverage B c ≤ v)
    (c : L) (hc : c ∈ F.image M.color) :
    ((H.image M.color).filter (Bad G M A B x c)).card ≤ u+2*v := by
  obtain ⟨e,he,ec⟩ := mem_image.mp hc
  obtain ⟨xe,late_c,y,hy,ye,few⟩ := first e he
  let Z := B.filter (M.hit c)
  let T := (Z.biUnion (G.bundle x)).image M.color
  have size : Z.card ≤ v := covered c (ec ▸ late_c)
  have small : T.card ≤ 2*v := by
    refine card_image_le.trans (card_biUnion_le.trans ?_)
    have le := sum_le_sum (s := Z) fun z hz => mult z (mem_filter.mp hz).1
    rw [sum_const,nsmul_eq_mul] at le
    exact le.trans ((Nat.mul_comm Z.card 2).le.trans (Nat.mul_le_mul_left 2 size))
  have sub : (H.image M.color).filter (Bad G M A B x c) ⊆
      late.filter (fun d => M.hit d y) ∪ T := by
    intro d hd
    obtain ⟨mem,bad⟩ := mem_filter.mp hd
    rcases bad with ⟨z,hz,f,xf,zf,fc,hit⟩ | ⟨z,hz,f,xf,zf,fd,hit⟩
    · have eq := M.proper xe xf (ec.trans fc.symm)
      subst f
      have same := other G x xe ye zf (fun h => xa (h.symm ▸ hy)) (fun h => xa (h.symm ▸ hz))
      obtain ⟨t,ht,td⟩ := mem_image.mp mem
      exact mem_union_left _ (mem_filter.mpr ⟨td ▸ (second t ht).2.1,same.symm ▸ hit⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨f,?_,fd⟩)
      refine mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,hit⟩,?_⟩
      exact mem_filter.mpr ⟨mem_univ _,fun h => xb (h.symm ▸ hz),xf,zf⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add few small))

theorem choose_swap (s : L → ℤ) (dis : Disjoint A B) (xa : x ∉ A) (xb : x ∉ B)
    (first : ∀ e ∈ F, G.Inc x e ∧ M.color e ∈ late ∧
      ∃ y ∈ A, G.Inc y e ∧ (late.filter (fun c => M.hit c y)).card ≤ u)
    (second : ∀ e ∈ H, G.Inc x e ∧ M.color e ∈ late ∧ ∃ y ∈ B, G.Inc y e)
    (mult : ∀ y ∈ B, (G.bundle x y).card ≤ 2)
    (covered : ∀ c ∈ late, M.coverage B c ≤ v)
    (nz : (late.filter fun c => s c ≠ 0).card ≤ a)
    (left : a+k ≤ F.card) (right : a+(u+2*v)+k ≤ H.card) :
    ∃ (P Q : Finset L) (σ : L ≃ L), Swap G M A B x P Q σ ∧
      P ⊆ late ∧ Q ⊆ late ∧ P.card = k ∧ Q.card = k ∧ ∀ c ∈ P ∪ Q, s c = 0 := by
  let C := F.image M.color
  let D := H.image M.color
  have subC : C ⊆ late := by
    intro c hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    exact (first e he).2.1
  have subD : D ⊆ late := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact (second e he).2.1
  have sep : Disjoint C D := by
    apply disjoint_left.mpr
    intro c hc hd
    obtain ⟨e,he,ec⟩ := mem_image.mp hc
    obtain ⟨f,hf,fc⟩ := mem_image.mp hd
    obtain ⟨xe,_,y,hy,ye,_⟩ := first e he
    obtain ⟨xf,_,z,hz,zf⟩ := second f hf
    have eq := M.proper xe xf (ec.trans fc.symm)
    subst f
    have same := other G x xe ye zf (fun h => xa (h.symm ▸ hy)) (fun h => xb (h.symm ▸ hz))
    exact disjoint_left.mp dis hy (same.symm ▸ hz)
  have cardC : C.card = F.card :=
    card_image_of_injOn fun _ he _ hf => M.proper (first _ he).1 (first _ hf).1
  have cardD : D.card = H.card :=
    card_image_of_injOn fun _ he _ hf => M.proper (second _ he).1 (second _ hf).1
  have few : ((C ∪ D).filter fun c => s c ≠ 0).card ≤ a :=
    (card_le_card (filter_subset_filter _ (union_subset subC subD))).trans nz
  obtain ⟨P,Q,σ,h⟩ := choose_pairs C D (Bad G M A B x) s (k := k) sep few
    (bad_bound G M A B x late F H xa xb first second mult covered)
    (by rwa [cardC]) (by rwa [cardD])
  refine ⟨P,Q,σ,⟨sep.mono h.first h.second,h.inv,h.left,h.right,h.fixed,?_,?_⟩,
    h.first.trans subC,h.second.trans subD,h.sizeP,h.sizeQ,h.zero⟩
  · intro l hl
    obtain ⟨e,he,ec⟩ := mem_image.mp (h.first hl)
    obtain ⟨xe,_,y,hy,ye,_⟩ := first e he
    exact ⟨y,hy,e,xe,ye,ec,fun hit => h.good l hl (.inl ⟨y,hy,e,xe,ye,ec,hit⟩)⟩
  · intro l hl
    obtain ⟨e,he,ec⟩ := mem_image.mp (h.second hl)
    obtain ⟨xe,_,y,hy,ye⟩ := second e he
    have ok := h.good _ (h.right l hl)
    rw [h.inv l] at ok
    exact ⟨y,hy,e,xe,ye,ec,fun hit => ok (.inr ⟨y,hy,e,xe,ye,ec,hit⟩)⟩

end MultiTotal.Trade
