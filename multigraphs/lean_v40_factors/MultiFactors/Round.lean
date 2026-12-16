import MultiFactors.Supply
import MultiFactors.Tests
import MultiFactors.Extract

/-! Rounding for an arbitrary number of factors at a stage,
with the tests supplied on the original edge names. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor Rounding
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype E] {k n a N : ℕ} {A : Finset E} {F : Fin n → Finset E}


structure Tests (a N : ℕ) (H : Finset (Finset V)) (W U : Finset (Finset E)) : Prop where
  mult : ∀ x ∈ P.X, ∀ y ∈ P.X, (G.bundle x y).card ≤ T.μ
  small : ∀ S ∈ H, S.card ≤ 1001 * (N*T.D)
  kind : ∀ S ∈ H, (S ⊆ P.X ∪ P.W ∧ S.card ≤ 1001 * T.n) ∨ ∃ i, S ⊆ (T.layer T.A T.D).B i
  few : ∀ x, (H.filter fun S => x ∈ S).card ≤ T.D^a
  stars : ∀ R ∈ W, ∃ x, ∀ e ∈ R, G.Inc x e
  size : ∀ R ∈ W, R.card ≤ T.D
  readers : ∀ x, (W.filter fun R => x ∈ Rounding.scope G R).card ≤ T.D^a
  more : ∀ x, (U.filter fun R => x ∈ Rounding.scope G R).card ≤ T.D^a
  limit : ∀ R ∈ U, R.card ≤ T.D^a

def layers (F : Fin n → Finset E) (k : ℕ) (c : Fin n) := T.layer (F c) k

variable {T} {H : Finset (Finset V)} {W U : Finset (Finset E)}

structure Selection (T : Frame P C) (F : Fin n → Finset E) (k N : ℕ)
    (H : Finset (Finset V)) (W U : Finset (Finset E)) where
  law : ∀ c, (T.layers F k c).Law
  w : Fin n → Pooled G (T.layers F k) law → ℝ
  M : Fin n → Finset (Pooled G (T.layers F k) law)
  agree : ∀ c e, w c (.inl e) = (T.layers F k c).weight e
  disjoint : Pairwise fun i j => Disjoint (M i) (M j)
  rounded : Rounded (pool G (T.layers F k) law) (available G (T.layers F k) law) w
    (fun c => (law c).m) P.X H (liftTests G (T.layers F k) law W)
      (liftTests G (T.layers F k) law U) T.D N M

theorem Supply.select (h : T.Supply A F k)
    (ready : PickAt T.D a T.μ N) (count : n ≤ T.D) (tests : T.Tests a N H W U) :
    Nonempty (T.Selection F k N H W U) := by
  let L := T.layers F k
  let q : ∀ c, (L c).Law := fun c => Classical.choice (h.law c)
  have size : Fintype.card (Fin n) ≤ T.D := (Fintype.card_fin n).le.trans count
  have base : ∀ c, (L c).Base := h.base
  obtain ⟨w,agree,laws⟩ := pool_law G L q
  have sep := available_disjoint G L q h.disjoint
  have reg : ∀ c, P.X ⊆ (L c).M := fun _ => subset_union_left
  obtain ⟨M,ok⟩ := PickAt.round (d := T.D) (p := a) (μ := T.μ) (N := N)
    ready (pool G L q) (available G L q) w (fun c => (q c).m)
    P.X H (liftTests G L q W) (liftTests G L q U) size sep
    (pool_mult G L q base reg tests.mult) laws tests.small
    (fun S hs => group_budget G L q base size S (fun _ => tests.kind S hs))
    tests.few (lift_stars G L q W tests.stars) (lift_size G L q W tests.size)
    (lift_few G L q W tests.readers) (lift_few G L q U tests.more) (lift_size G L q U tests.limit)
  exact ⟨q,w,M,agree,fun i j ne => (sep ne).mono (ok.good i).1 (ok.good j).1,ok⟩

namespace Selection

variable (s : T.Selection F k N H W U)

def kept := retained G (T.layers F k) s.law s.M

theorem good (c : Fin n) : s.kept c ⊆ F c ∧ G.Matching (s.kept c) :=
  retained_good G (T.layers F k) s.law s.M s.rounded.good c

theorem separate : Pairwise fun i j => Disjoint (s.kept i) (s.kept j) :=
  retained_disjoint G (T.layers F k) s.law s.M s.disjoint

end Selection

end
end MultiTotal.Division.Frame
