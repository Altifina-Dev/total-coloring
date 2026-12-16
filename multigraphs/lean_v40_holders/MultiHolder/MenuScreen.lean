import MultiHolder.Menu
import MultiTransfer.Contact

/-! The guard used in the transfer estimates is the menu neighborhood
with the vertex itself removed, even at a live site outside the exterior. -/

namespace TotalColoring.Oriented.System

open Finset Extraction
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (s : D.Screen) (eq : s.near = MultiTotal.First.Contacts.near G d θ X A j)

include eq

theorem multi_erased (x : V) (hx : x ∈ S) :
    ((D.multiMenu h).graph.closed (.inl x)).erase (.inl x) =
      (s.near x).map (embed V C (Route V n)) := by
  let e := embed V C (Route V n)
  let f := j.trans e
  have incl (a : Z) (ha : a ∈ X) : f a ∈ S.map e := mem_map.mpr ⟨j a,h.incl a ha,rfl⟩
  rw [eq]
  change (closed G d θ X A f (S.map e) (e x)).erase (e x) = _
  by_cases inside : x ∈ X.map j
  · obtain ⟨a,ha,rfl⟩ := mem_map.mp inside
    change (closed G d θ X A f (S.map e) (f a)).erase (f a) = _
    rw [Contacts.erased f incl a ha, MultiTotal.First.Contacts.near_map G d θ X A j ha, map_map]
  have no (a : Z) (ha : a ∈ X) (same : f a = e x) : False :=
    inside (mem_map.mpr ⟨a,ha,e.injective same⟩)
  rw [Contacts.closed_other f (mem_map.mpr ⟨x,hx,rfl⟩) no, erase_singleton,
    MultiTotal.First.Contacts.near_off G d θ X A j inside, map_empty]

theorem multi_closed (x : V) (hx : x ∈ S) :
    (D.multiMenu h).graph.closed (.inl x) =
      insert (.inl x) ((s.near x).map (embed V C (Route V n))) := by
  have mem : Sum.inl x ∈ (D.multiMenu h).real := mem_map.mpr ⟨x,hx,rfl⟩
  rw [← D.multi_erased h s eq x hx, insert_erase ((D.multiMenu h).refl _ mem)]

theorem multi_closed_iff (x : V) (hx : x ∈ S) (y : V) :
    Sum.inl y ∈ (D.multiMenu h).graph.closed (.inl x) ↔ y = x ∨ y ∈ s.near x := by
  rw [D.multi_closed h s eq x hx, mem_insert, Sum.inl.injEq]
  exact or_congr_right (mem_map' (embed V C (Route V n)))

end
end TotalColoring.Oriented.System
