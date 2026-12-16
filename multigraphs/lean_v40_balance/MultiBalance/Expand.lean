import MultiBalance.ExpandLatin

/-!
## Decoding any covering family of the expanded graph

Every added vertex sees every color in the initial coloring and hence
in any covering family. A color on just one attachment would force the
opposite row to match injectively into the first row minus its zero.
Thus the two attachments carry one common color in every such family.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {r : ℕ} [NeZero r]

namespace Expansion

variable {A : G.Painting (Fin r)} {B : Classes (graph A) (Fin r)}

def Attaches (B : Classes (graph A) (Fin r)) (f : E → Fin r) : Prop :=
  ∀ e s, B.edge (f e) (.inl (port G e s)) (.inr (e,s,0))

theorem Attaches.proper {f : E → Fin r} (h : Attaches B f) {x : V} {e g : E}
    (he : G.Inc x e) (hg : G.Inc x g) (eq : f e = f g) : e = g := by
  obtain ⟨s,rfl⟩ := port_of_inc he
  obtain ⟨t,same⟩ := port_of_inc hg
  have left := h e s
  rw [eq,same] at left
  exact congrArg Prod.fst (Sum.inr.inj (B.unique left (h g t)))

theorem hits {D : G.Painting (Fin r)} (h : Attaches B D.color) (i : Fin r) (x : V) :
    ¬ B.free i (.inl x) ↔ D.hit i x := by
  constructor
  · intro hn
    simp only [Classes.free, not_forall, not_not] at hn
    obtain ⟨y,hy⟩ := hn
    obtain ⟨c,hc⟩ := B.sub hy
    rcases y with (y | ⟨e,s,k⟩)
    · exact False.elim hc
    · simp only [mark] at hc
      obtain ⟨rfl,rfl,_⟩ := hc
      exact ⟨e,port_inc G e s,B.color (h e s) hy⟩
  · rintro ⟨e,he,rfl⟩ free
    obtain ⟨s,rfl⟩ := port_of_inc he
    exact free _ (h e s)

variable [Fintype V] [Fintype E]

theorem saturated (full : B.covers) (e : E) (s : Bool) (k i : Fin r) :
    ∃ y, B.edge i (.inr (e,s,k)) y := by
  let x : Vertex V E r := .inr (e,s,k)
  have old : (univ.filter fun c => (classes A).free c x) = ∅ :=
    eq_empty_of_forall_notMem fun c h => latin A e s k c (mem_filter.mp h).2
  have eq := Nat.add_left_cancel ((B.free_card_of_cover full x).trans
    ((classes A).free_card_of_cover (cover A) x).symm)
  rw [old,card_empty] at eq
  by_contra no
  have free : B.free i x := fun y h => no ⟨y,h⟩
  exact (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,free⟩⟩).ne' eq

theorem across (full : B.covers) (e : E) (s : Bool) (i : Fin r)
    (h : B.edge i (.inl (port G e s)) (.inr (e,s,0))) :
    B.edge i (.inl (port G e (!s))) (.inr (e,!s,0)) := by
  by_contra no
  have row (k : Fin r) : ∃ j, B.edge i (.inr (e,!s,k)) (.inr (e,s,j)) := by
    obtain ⟨y,hy⟩ := saturated full e (!s) k i
    obtain ⟨c,hc⟩ := B.sub hy
    rcases y with (y | ⟨f,t,j⟩)
    · simp only [mark] at hc
      obtain ⟨rfl,rfl,_⟩ := hc
      exact (no (B.symm hy)).elim
    · simp only [mark,Bool.not_not] at hc
      obtain ⟨rfl,rfl,_⟩ := hc
      exact ⟨j,hy⟩
  choose f hf using row
  have inj : Function.Injective f := by
    intro k l eq
    have hk := hf k
    rw [eq] at hk
    exact congrArg (fun p : E × Bool × Fin r => p.2.2)
      (Sum.inr.inj (B.unique (B.symm hk) (B.symm (hf l))))
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj 0
  have hit := hf k
  rw [hk] at hit
  exact Sum.inl_ne_inr (B.unique (B.symm h) (B.symm hit))

theorem decode (full : B.covers) :
    ∃ D : G.Painting (Fin r), ∀ i x, ¬ B.free i (.inl x) ↔ D.hit i x := by
  have right (e : E) : ∃ c, B.edge c (.inl (port G e true)) (.inr (e,true,0)) :=
    full _ _ ⟨A.color e,attached A e true⟩
  choose f hf using right
  have both : Attaches B f := by
    intro e s
    cases s
    · exact across full e true (f e) (hf e)
    · exact hf e
  let D : G.Painting (Fin r) := ⟨f,both.proper⟩
  exact ⟨D,hits (D := D) both⟩

end Expansion

/-- A simple-graph encoding with the original hit patterns. Every covering
recoloring decodes to a proper painting of the same named edges. -/
theorem Painting.expand [Fintype V] [Fintype E] (A : G.Painting (Fin r)) :
    ∃ (W : Type) (_ : Fintype W) (u : V ↪ W) (K : SimpleGraph W)
        (M : Classes K (Fin r)),
      M.covers ∧ (∀ i x, ¬ M.free i (u x) ↔ A.hit i x) ∧
        ∀ B : Classes K (Fin r), B.covers →
          ∃ D : G.Painting (Fin r), ∀ i x, ¬ B.free i (u x) ↔ D.hit i x :=
  ⟨Expansion.Vertex V E r, inferInstance, Function.Embedding.inl, Expansion.graph A,
    Expansion.classes A, Expansion.cover A,
    Expansion.hits (D := A) (B := Expansion.classes A) (Expansion.attached A),
    fun _ full => Expansion.decode full⟩

end
end MultiTotal.Graph
