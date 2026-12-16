import MultiDivision.Feed
import MultiAttach.Choose

/-! Expanding the groups recovers a coloring of the original
late edges. The sets of colors at untouched vertices agree exactly. -/

namespace MultiTotal.Attach

open Finset Graph Bits
open scoped Classical
noncomputable section

variable {V E I P : Type} {G : Graph V E} {C F : I → Type}
    {loc : V → Option (Σ i, C i)} {sep : Separate G loc} {H : ∀ i, Graph (C i) (F i)}
    (A : (assemble G loc sep H).Painting P)

def expand : G.Painting P where
  color e := A.color (.inl e)
  proper := by
    intro x e t he ht eq
    exact Sum.inl.inj (A.proper (push_inc G (target loc) sep.ok he :
      (assemble G loc sep H).Inc (target loc x) (.inl e))
      (push_inc G (target loc) sep.ok ht) eq)

theorem expand_hit {x : V} (hx : loc x = none) (c : P) :
    (expand A).hit c x ↔ A.hit c (.inl x) := by
  constructor
  · rintro ⟨e,inc,eq⟩
    refine ⟨.inl e,?_,eq⟩
    rw [← (target_left loc x x).mpr ⟨hx,rfl⟩]
    exact push_inc G (target loc) sep.ok inc
  · rintro ⟨e,inc,eq⟩
    rcases e with e | ⟨i,e⟩
    · refine ⟨e,?_,eq⟩
      rcases inc with a | b
      · exact .inl ((target_left loc (G.a e) x).mp a).2
      · exact .inr ((target_left loc (G.b e) x).mp b).2
    · rcases inc with a | b
      · exact (Sum.inr_ne_inl a).elim
      · exact (Sum.inr_ne_inl b).elim

variable {B : Type} [DecidableEq B] [DecidableEq P]
    {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ} {θ ν : ℝ} {paint : V → Option B}
    {O : Finset V} {L : Finset (Finset V)} {f : ↥O → B ⊕ P}

theorem expand_labels
    (h : Extended J d θ ν O L paint Function.Embedding.inl A f)
    (out : ∀ x ∈ O, loc x = none) :
    Extended J d θ ν O L paint (Function.Embedding.refl V) (expand A) f :=
  ⟨h.proper,h.agree,fun x c eq hit =>
    h.free x c eq ((expand_hit A (out _ x.property) _).mp hit),h.light⟩

end
end MultiTotal.Attach

namespace MultiTotal.Bits

open Finset Graph Attach
open scoped Classical
noncomputable section

variable {Z D I C : Type} [Fintype Z] [Fintype D] [Fintype I] [DecidableEq C]

def Divided (G : Graph Z D) (W : I → Finset Z) (p : ℕ) (u : ℝ)
    (H : SimpleGraph Z) [DecidableRel H.Adj] (d : ℕ) (θ ν : ℝ)
    (O : Finset Z) (L : Finset (Finset Z)) (paint : Z → Option C) : Prop :=
  ∃ (B T : I → Type) (_ : ∀ i, Fintype (B i)) (_ : ∀ i, Fintype (T i))
    (loc : Z → Option (Σ i, B i)) (sep : Separate G loc) (K : ∀ i, Graph (B i) (T i)),
    (∀ i, part loc i = W i) ∧ stays loc = Odd.untouched W ∧
    (∀ i, Model (K i) p (G.boundary (W i)).card (load G loc i) u) ∧
    ∀ F : PairedParts (Z ⊕ Σ i, B i),
      (∀ x ∈ O, ∀ U ∈ F.blocks, Sum.inl x ∉ U) →
      ∃ (A : (assemble G loc sep K).Painting (Fin p)) (f : ↥O → C ⊕ Fin p),
        F.Ready A ∧ F.Balanced A ∧
        Extended H d θ ν O L paint Function.Embedding.inl A f ∧
        Extended H d θ ν O L paint (Function.Embedding.refl Z) (expand A) f

end
end MultiTotal.Bits

namespace MultiTotal.Walk.Painted

open Finset Graph Bits Attach TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U Y Y' : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d n k : ℕ} {u σ θ δ ν : ℝ} {Z J : Type} [Fintype Z]
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {part : J → Finset V} {K : Trial V C m → Prop} {paint : V → Option C}
    {W D : Type} [Fintype W] [Fintype D] {N : Graph Z D}
    {groups : W → Finset Z} {p : ℕ} {t : ℝ}

set_option maxHeartbeats 2400000 in
theorem divide
    (done : Painted G R F U Y Y' S A B u H O L j part d θ δ ((σ^2)^2) ν K paint)
    (hd : 0 < d) (hc : First.Contacts H d σ O L)
    (size : ∀ T ∈ L, T.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale p d k n (σ^2) ν θ)
    (input : Colored N groups p t)
    (out : ∀ x ∈ O, ∀ i, x ∉ groups i)
    (two : ∀ x ∈ O, paint (j x) = none → N.deg x + 2 = p) :
    Divided N groups p t H d θ ν O L (paint ∘ j) := by
  obtain ⟨B',T,fin,inst,loc,sep,K',c,parts,stay,data,ok,_⟩ := input
  have off (x) (hx : x ∈ O) : loc x = none :=
    (mem_stays loc).mp (by rw [stay]; simp only [Odd.untouched,mem_filter,mem_univ,true_and]; exact out x hx)
  let M : (assemble N loc sep K').Painting (Fin p) :=
    ⟨c,fun {x _ _} a b => ok x ((assemble N loc sep K').mem_star.mpr ⟨mem_univ _,a⟩) ((assemble N loc sep K').mem_star.mpr ⟨mem_univ _,b⟩)⟩
  refine ⟨B',T,fin,inst,loc,sep,K',parts,stay,data,?_⟩
  intro F' outside
  have deg : ∀ x ∈ O, paint (j x) = none →
      (assemble N loc sep K').deg (.inl x) + 2 = Fintype.card (Fin p) := by
    intro x hx free
    simp only [degree_left,off x hx,ite_true,Fintype.card_fin]
    exact two _ hx free
  obtain ⟨A',f,ready,bal,ext⟩ := done.exterior hd hc size
    (by rw [Fintype.card_fin]; exact scale : TotalColoring.Kempe.Scale
      (Fintype.card (Fin p)) d k n (σ^2) ν θ) M F' Function.Embedding.inl outside deg
  exact ⟨A',f,ready,bal,ext,expand_labels A' ext off⟩

end
end MultiTotal.Walk.Painted
