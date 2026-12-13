import TotalColoring.Geometry
import TotalColoring.SlotsMatchingInput

/-! Section 11. Color disjoint pieces successively, retaining all initial
vertex and edge colors. A local coloring must avoid the colors already
visible across the boundary. The certificate for the chosen colors can
refer to the whole assignment on one piece. -/

namespace TotalColoring

open Conformability SimpleGraph Finset
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {d : ℕ}

structure Paint (G : SimpleGraph V) (d : ℕ) where
  vertex : V → Option (Fin (d + 2))
  edge : G.edgeSet → Option (Fin (d + 2))
  proper : ∀ (e f : G.edgeSet) v c, v ∈ e.val → v ∈ f.val → edge e = some c → edge f = some c → e = f
  adjacent : ∀ x y c, G.Adj x y → vertex x = some c → vertex y ≠ some c
  compatible : ∀ x (e : G.edgeSet) c, x ∈ e.val → vertex x = some c → edge e ≠ some c

namespace Paint

variable (B : Paint G d) (C : I → Piece G)
    (test : (i : I) → (Fin (C i).n → Fin (d + 2)) → Prop)

/-- The local assignment works against any previously chosen exterior colors. -/
def CanAssign (i : I) : Prop :=
  ∀ old : V → Option (Fin (d + 2)), ∃ f : Fin (C i).n → Fin (d + 2),
    (∀ x y, G.Adj ((C i).inclusion x) ((C i).inclusion y) → f x ≠ f y) ∧
    (∀ x y, G.Adj ((C i).inclusion x) y → y ∉ Set.range (C i).inclusion →
      old y ≠ some (f x)) ∧
    (∀ x (e : G.edgeSet), (C i).inclusion x ∈ e.val → B.edge e ≠ some (f x)) ∧ test i f

theorem simultaneous [Fintype I]
    (separate : ∀ i j x y, (C i).inclusion x = (C j).inclusion y → i = j)
    (remaining : ∀ v, B.vertex v = none ↔ ∃ i x, (C i).inclusion x = v)
    (can : ∀ i, B.CanAssign C test i) :
    ∃ Q : PartialTotalColoring G (Fin (d + 2)), Q.edge = B.edge ∧
      (∀ v c, B.vertex v = some c → Q.vertex v = c) ∧
      ∀ i, test i (fun x => Q.vertex ((C i).inclusion x)) := by
  classical
  have build (T : Finset I) : ∃ f : V → Option (Fin (d + 2)),
      (∀ v c, B.vertex v = some c → f v = some c) ∧
      (∀ i ∉ T, ∀ x, f ((C i).inclusion x) = none) ∧
      (∀ x y c, G.Adj x y → f x = some c → f y ≠ some c) ∧
      (∀ x (e : G.edgeSet) c, x ∈ e.val → f x = some c → B.edge e ≠ some c) ∧
      ∀ i ∈ T, ∃ g, test i g ∧ ∀ x, f ((C i).inclusion x) = some (g x) := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨B.vertex, fun _ _ h => h, fun i _ x => (remaining _).mpr ⟨i, x, rfl⟩,
        B.adjacent, B.compatible, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨f, old, absent, valid, edges, checks⟩ := ih
      obtain ⟨g, inside, outside, free, check⟩ := can i f
      let F (v : V) := if h : ∃ x, (C i).inclusion x = v then some (g h.choose) else f v
      have new (x : Fin (C i).n) : F ((C i).inclusion x) = some (g x) := by
        have h : ∃ y, (C i).inclusion y = (C i).inclusion x := ⟨x, rfl⟩
        unfold F
        rw [dite_eq_left h, (C i).inclusion.injective h.choose_spec]
      have keep (v : V) (h : v ∉ Set.range (C i).inclusion) : F v = f v := dite_eq_right h
      have other {j : I} (ne : j ≠ i) (x : Fin (C j).n) :
          F ((C j).inclusion x) = f ((C j).inclusion x) :=
        keep _ (fun ⟨y, eq⟩ => ne (separate _ _ _ _ eq.symm))
      refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
      · intro v c hv
        rw [keep, old _ _ hv]
        rintro ⟨x, rfl⟩
        rw [(remaining _).mpr ⟨i, x, rfl⟩] at hv
        contradiction
      · intro j hj x
        obtain ⟨ne, prev⟩ := not_or.mp (mt mem_insert.mpr hj)
        rw [other ne, absent _ prev]
      · intro v w c adj hv hw
        by_cases vx : v ∈ Set.range (C i).inclusion
        · obtain ⟨x, rfl⟩ := vx
          rw [new] at hv
          obtain rfl := Option.some.inj hv
          by_cases wy : w ∈ Set.range (C i).inclusion
          · obtain ⟨y, rfl⟩ := wy
            rw [new] at hw
            exact inside _ _ adj (Option.some.inj hw).symm
          · rw [keep w wy] at hw
            exact outside _ _ adj wy hw
        rw [keep v vx] at hv
        by_cases wy : w ∈ Set.range (C i).inclusion
        · obtain ⟨y, rfl⟩ := wy
          rw [new] at hw
          obtain rfl := Option.some.inj hw
          exact outside _ _ adj.symm vx hv
        · rw [keep w wy] at hw
          exact valid v w c adj hv hw
      · intro v e c inc hv
        by_cases vx : v ∈ Set.range (C i).inclusion
        · obtain ⟨x, rfl⟩ := vx
          rw [new] at hv
          obtain rfl := Option.some.inj hv
          exact free x e inc
        · rw [keep v vx] at hv
          exact edges v e c inc hv
      · intro j hj
        rcases mem_insert.mp hj with rfl | prev
        · exact ⟨g, check, new⟩
        · obtain ⟨v, ok, hv⟩ := checks j prev
          have ne : j ≠ i := fun eq => hi (eq ▸ prev)
          exact ⟨v, ok, fun x => (other ne x).trans (hv x)⟩
  obtain ⟨f, old, _, valid, edges, checks⟩ := build univ
  have total (v : V) : ∃ c, f v = some c := by
    cases hv : B.vertex v with
    | some c => exact ⟨c, old v c hv⟩
    | none =>
      obtain ⟨i, x, rfl⟩ := (remaining v).mp hv
      obtain ⟨g, _, matchg⟩ := checks i (mem_univ i)
      exact ⟨_, matchg x⟩
  choose v paint using total
  let col := SimpleGraph.Coloring.mk (G := G) v (by
    intro x y adj eq
    exact valid x y _ adj (paint x) ((paint y).trans (congrArg some eq.symm)))
  have compatible (e : G.edgeSet) (x : V) (c : Fin (d + 2))
      (inc : x ∈ e.val) (he : B.edge e = some c) : col x ≠ c :=
    fun eq => edges x e c inc ((paint x).trans (congrArg some eq)) he
  refine ⟨⟨col, B.edge, B.proper, compatible⟩, rfl, ?_, ?_⟩
  · exact fun x c hx => Option.some.inj ((paint x).symm.trans (old x c hx))
  · intro i
    obtain ⟨g, ok, eq⟩ := checks i (mem_univ i)
    have same : (fun x => v ((C i).inclusion x)) = g :=
      funext fun x => Option.some.inj ((paint _).symm.trans (eq x))
    exact same.symm ▸ ok

end Paint

end TotalColoring
