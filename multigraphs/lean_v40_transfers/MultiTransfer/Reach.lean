import MultiTransfer.Relations
import TotalColoring.SelectionLocalPaths

/-! Any fixed sequence of steps through the test sets and paths has
bounded incidence in both directions. The labels can record one color
or a test of all colors together. -/

namespace MultiTotal.Holder

open Finset TotalColoring.Oriented
open TotalColoring.Oriented.System (Trial visits visits_card)
open scoped Classical
noncomputable section

variable {V A Q : Type} [Fintype V] [Fintype A] [Fintype Q]
    {a b : ℕ} (R : A → V → Prop) (T : V → Q → Prop)

def motion (v w : V) := join (flip R) R v w ∨ join T (flip T) v w

def checks (r n : ℕ) (i : Option (Fin r) × A) (q : Q) :=
  join (join R (steps (motion R T) n)) T i.2 q

def checkBound (r n a b : ℕ) := (r+1)*((a*(a*a+b*b)^n)*b)

variable {R T}

theorem incidence_checks (h : Incidence R a) (g : Incidence T b) (r n : ℕ) :
    Incidence (checks R T r n) (checkBound r n a b) := by
  have move : Incidence (motion R T) (a*a+b*b) :=
    (h.rev.chain h).either (g.chain g.rev)
  exact ((h.chain (move.steps_bound n)).chain g).labels r

theorem overlap_checks (h : Incidence R a) (g : Incidence T b) (r n : ℕ) :
    Incidence (join (checks R T r n) (flip (checks R T r n))) (checkBound r n a b ^ 2) := by
  rw [sq]
  have c := incidence_checks h g r n
  exact c.chain c.rev

omit [Fintype A] [Fintype V] [Fintype Q] in
theorem motion_refl (h : ∀ v, ∃ i, R i v) (T : V → Q → Prop) (v : V) :
    motion R T v v := by
  obtain ⟨i,hi⟩ := h v
  exact .inl ⟨i,hi,hi⟩

omit [Fintype A] [Fintype V] [Fintype Q] in
theorem checks_base {r : ℕ} {i : Option (Fin r) × A} {v : V} {q : Q}
    (hit : R i.2 v) (visit : T v q) : checks R T r 0 i q :=
  ⟨v,⟨v,hit,rfl⟩,visit⟩

omit [Fintype V] in
theorem steps_snoc {B : V → V → Prop} {v w x : V} {n : ℕ}
    (pre : steps B n v w) (last : B w x) : steps B (n+1) v x := by
  induction n generalizing v with
  | zero =>
    change v = w at pre
    subst w
    exact ⟨x,last,rfl⟩
  | succ n ih =>
    obtain ⟨y,vy,yw⟩ := pre
    exact ⟨y,vy,ih yw⟩

omit [Fintype A] [Fintype V] [Fintype Q] in
theorem checks_move {r n : ℕ} {i : Option (Fin r) × A} {p q : Q} {v w : V}
    (old : checks R T r n i p) (x : T v p) (hit : motion R T v w) (y : T w q) :
    checks R T r (n+2) i q := by
  obtain ⟨z,⟨u,site,pre⟩,visit⟩ := old
  have last : motion R T z v := .inr ⟨p,visit,x⟩
  exact ⟨w,⟨u,site,steps_snoc (steps_snoc pre last) hit⟩,y⟩

variable [DecidableEq V] {C : Type} [Fintype C] [DecidableEq C]
    {S : Finset V} {m : ℕ} {t τ : ℝ} (D : System C S m t τ)

def positivePath (v : V) (q : Trial V C m) :=
  0 < full S D.weights q ∧ v ∈ visits q

def pathBound (m N d : ℕ) := d * TotalColoring.Oriented.System.routeCap m ((N+3)*d) + (2*m+4)

omit [DecidableEq C] in
theorem path_incidence {d N : ℕ} (support : D.RowSupport ((N+3)*d))
    (rd : Fintype.card C ≤ d) :
    Incidence (positivePath D) (pathBound m N d) := by
  constructor
  · intro x
    exact (D.visit_card support x _ (fun _ h => by have hi := mem_fibers.mp h; exact hi)).trans
      ((Nat.mul_le_mul_right _ rd).trans (Nat.le_add_right _ _))
  intro q
  exact (card_le_card (t := visits q) (fun _ h => (mem_fibers.mp h).2)).trans
    ((visits_card q).trans (Nat.le_add_left _ _))

end
end MultiTotal.Holder
