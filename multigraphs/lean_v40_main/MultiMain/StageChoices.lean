import MultiMain.StageTransition
import MultiMain.StageRead
import MultiMain.StageBoundary
import MultiMain.CandidateTotals

/-! A common choice of erasures for all miss tests, for boundary
arrivals and for boundary departures. The quotas are the actual numbers
of missed matchings. The choice at one endpoint may be reciprocated at
the other endpoint only under the same name. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} {G : Graph V E} {D A : Finset E} {T : Finset (Finset V)}
    {B : I → Finset E} {Y : I → Finset V} {c : I → V → ℕ} {a : I → ℝ}
    {d N p j t l : ℕ} {θ γ β : ℝ}

structure Tests (G : Graph V E) (D : Finset E) (T : Finset (Finset V))
    (B : I → Finset E) (Y : I → Finset V) (c : I → V → ℕ) (a : I → ℝ)
    (d N p : ℕ) : Prop where
  singles : ∀ x, {x} ∈ T
  few : ∀ x, (T.filter fun U => x ∈ U).card ≤ d^p
  size : ∀ U ∈ T, U.card ≤ 1001 * (N*d)
  cover : ∀ y, Covers G D T y d
  pads : ∀ i, (Y i).card ≤ 2002 * (N*d)
  sep : ∀ i k, i ≠ k → Disjoint (Y i) (Y k)
  param : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  boundary : ∀ i, Boundary G (B i) (Y i) (c i) T d N (a i)

def allowanceMean (N : ℕ) (γ : ℝ) := 2002 * (N:ℝ) + 200012 * N / γ

private theorem mean_cap (np : 0 < N) (gp : 0 < γ) (dp : 0 < d) {r : ℕ}
    (rd : r ≤ d) {b : ℝ} (le : b ≤ 1) :
    boundaryMean d N r b γ ≤ allowanceMean N γ * d := by
  have one : (1:ℝ) ≤ N := by exact_mod_cast np
  have low : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have en : err d ≤ (d:ℝ) := Real.rpow_le_self_of_one_le low (by norm_num)
  have cap : (r:ℝ) * b ≤ d := (mul_le_of_le_one_right (by positivity) le).trans
    (Nat.cast_le.mpr rd)
  have first : 12 * (r:ℝ) * b / (N * γ) ≤ 12 * N * d / γ := by
    have cmp := mul_le_mul_of_nonneg_right (one_le_pow₀ one (n := 2)) (Nat.cast_nonneg (α := ℝ) d)
    rw [div_le_div_iff₀ (by positivity) gp]
    linarith only [mul_le_mul_of_nonneg_right cmp gp.le, mul_le_mul_of_nonneg_right cap gp.le]
  have nextCost : 200000 * (N:ℝ) * err d / γ ≤ 200000 * N * d / γ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left en (by positivity)) gp.le
  unfold boundaryMean allowanceMean
  simp only [div_eq_mul_inv] at first nextCost ⊢
  linarith only [first, nextCost, show 0 ≤ (N:ℝ)*d by positivity]

abbrev Index (T : Finset (Finset V)) (I : Type) := ↥T ⊕ (I × Bool)

def group (T : Finset (Finset V)) (Y : I → Finset V) : Index T I → Finset V
  | .inl U => U.val
  | .inr z => Y z.1

def flag (G : Graph V E) (T : Finset (Finset V)) (D : Finset E)
    (B : I → Finset E) (Y : I → Finset V) : Index T I → V → E → Prop
  | .inl U => enter G D U.val
  | .inr (i,true) => enter G (B i) (Y i)
  | .inr (i,false) => leave (B i) (Y i)

def charge (T : Finset (Finset V)) (a : I → ℝ) (d N r : ℕ) (γ : ℝ) : Index T I → ℝ
  | .inl U => pointRate d N r γ * U.val.card
  | .inr z => boundaryMean d N r (a z.1) γ

variable [Fintype I] (u : Tests G D T B Y c a d N p)

include u

theorem Tests.load (x : V) :
    (univ.filter fun z : Index T I => x ∈ group T Y z).card ≤ d^p + 2 := by
  have lhs : (univ.filter fun U : ↥T => x ∈ U.val).card ≤ d^p := by
    apply le_trans _ (u.few x)
    exact card_le_card_of_injOn Subtype.val
      (fun z hz => mem_filter.mpr ⟨z.property, (mem_filter.mp hz).2⟩) Subtype.val_injective.injOn
  have rhs : (univ.filter fun z : I × Bool => x ∈ Y z.1).card ≤ 2 := by
    rw [show 2 = (univ : Finset Bool).card by simp]
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
    intro z hz w hw eq
    refine Prod.ext ?_ eq
    by_contra ne
    exact disjoint_left.mp (u.sep z.1 w.1 ne) (mem_filter.mp hz).2 (mem_filter.mp hw).2
  rw [card_filter, Fintype.sum_sum_type]
  rw [card_filter] at lhs rhs
  exact Nat.add_le_add lhs rhs

omit [Fintype I] in
theorem Tests.group_size (dp : 0 < d) (nd : 2002 * N ≤ d) (z : Index T I) :
    (group T Y z).card ≤ d^(p+2) := by
  have small : (group T Y z).card ≤ 2002 * (N*d) := by
    rcases z with z | z
    · exact (u.size z.val z.property).trans (Nat.mul_le_mul_right _ (by decide))
    · exact u.pads z.1
  rw [← mul_assoc] at small
  exact small.trans ((Nat.mul_le_mul_right _ nd).trans
    ((sq d).symm.le.trans (Nat.pow_le_pow_right dp (by omega))))

variable [Fintype V] [Fintype E] {S : V → Finset E}

omit [Fintype I] [Fintype E] in
theorem Tests.mean {m : V → ℕ} (dp : 0 < d) (np : 0 < N) (gp : 0 < γ) {r : ℕ}
    (rd : r ≤ d) (inc : ∀ x, ∀ e ∈ S x, G.Inc x e) (miss : MissBound T m r N d)
    (z : Index T I) :
    expected S m (γ*d/3) (flag G T D B Y z) ≤ charge T a d N r γ z := by
  rcases z with U | ⟨i, _ | _⟩
  · exact test_mean U.val inc gp dp np miss fun y _ => u.cover y
  · exact ((u.boundary i).means dp np rd (u.param i).1 gp inc miss).2
  · exact ((u.boundary i).means dp np rd (u.param i).1 gp inc miss).1

omit [Fintype I] [Fintype V] [Fintype E] in
theorem Tests.cap (dp : 0 < d) (np : 0 < N) (gp : 0 < γ) {r : ℕ}
    (rd : r ≤ d) (one : pointRate d N r γ ≤ 1) (z : Index T I) :
    charge T a d N r γ z ≤ allowanceMean N γ * d := by
  rcases z with U | z
  · have size : (U.val.card : ℝ) ≤ 1001 * ((N:ℝ)*d) := by exact_mod_cast u.size U.val U.property
    apply (mul_le_of_le_one_left (Nat.cast_nonneg _) one).trans
    unfold allowanceMean
    linarith only [size, show 0 ≤ (N:ℝ) * d by positivity,
      show 0 ≤ 200012 * (N:ℝ) / γ * d by positivity]
  · exact mean_cap np gp dp rd (u.param z.1).2

omit u in
private theorem count_exp (hd : 2 ≤ d) (p : ℕ) :
    (d^p + 2)*(d+1) ≤ d^(p+4) ∧ d^(p+2)*(d+1) ≤ d^(p+4) := by
  have one : 1 ≤ d^p := Nat.one_le_pow p d (by omega)
  have size : d+1 ≤ d^2 := by nlinarith
  have small : d^p + 2 ≤ d^(p+2) := by
    rw [pow_add]
    nlinarith [Nat.pow_le_pow_left hd 2]
  have bound : d^(p+2)*(d+1) ≤ d^(p+4) := by
    rw [show p + 4 = p + 2 + 2 by omega, pow_add _ (p+2)]
    exact Nat.mul_le_mul_left _ size
  exact ⟨(Nat.mul_le_mul_right _ small).trans bound, bound⟩

abbrev EraseAll (d N p j : ℕ) (γ : ℝ) :=
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq E]
        (G : Graph V E) (R D : Finset E) (T : Finset (Finset V)) (m : V → ℕ)
        (B : I → Finset E) (Y : I → Finset V) (c : I → V → ℕ) (a : I → ℝ),
      Tests G D T B Y c a d N p →
      (∀ x, (G.star R x).card ≤ d) →
      (∀ x, γ*d/3 + m x ≤ ((G.star (R ∩ D) x).card : ℝ)) →
      MissBound T m (2^j) N d →
      ∃ Q : V → Finset E, Erasure G R D m d Q ∧
        (∀ U ∈ T, (∑ y ∈ U, ((incoming G Q y).card : ℝ)) ≤
          pointRate d N (2^j) γ * U.card + err d) ∧
        (∀ i, (tally Q (enter G (B i) (Y i)) : ℝ) ≤ boundaryMean d N (2^j) (a i) γ + err d) ∧
        (∀ i, (tally Q (leave (B i) (Y i)) : ℝ) ≤ boundaryMean d N (2^j) (a i) γ + err d)

omit [Fintype I] u in
private theorem incoming_real [eqE : DecidableEq E] (G : Graph V E) (Q : V → Finset E)
    (D : Finset E) (sub : ∀ x, Q x ⊆ G.star D x) (Y : Finset V) :
    (∑ y ∈ Y, ((incoming G Q y).card : ℝ)) ≤ (tally Q (enter G D Y) : ℝ) := by
  have eq : eqE = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [eq, ← Nat.cast_sum]
  apply (Nat.cast_le (α := ℝ)).mpr
  exact incoming_tally (G := G) (Q := Q) (B := D) sub Y

omit u in
theorem choose_erasures (N p : ℕ) (np : 0 < N) (γ : ℝ) (gp : 0 < γ) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ j, Width d j → EraseAll d N p j γ := by
  have cp : 1 ≤ allowanceMean N γ := by
    unfold allowanceMean
    linarith only [show (1:ℝ) ≤ N by exact_mod_cast np, show 0 ≤ 200012 * (N:ℝ) / γ by positivity]
  obtain ⟨D₁,choose⟩ := directed (p+4) (allowanceMean N γ) cp
  obtain ⟨D₂,scale⟩ := candidate_scale N np gp
  refine ⟨max (max D₁ D₂) (2002*N),?_⟩
  intro d hd j w V E I _ _ _ _ G R D T m B Y c a u deg size miss
  obtain ⟨ready,nd⟩ := max_le_iff.mp hd
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp ready
  have s := scale d hd₂ j w
  have two : 2 ≤ d := by omega
  have bp : 0 < γ*d/3 := by have := w.dp; positivity
  let S := G.star (R ∩ D)
  have sub (x) : S x ⊆ G.star R x := filter_subset_filter _ inter_subset_left
  have small (x) : m x ≤ d := by
    have le : (m x : ℝ) ≤ (S x).card := (le_add_of_nonneg_left bp.le).trans (size x)
    exact (Nat.cast_le.mp le).trans ((card_le_card (sub x)).trans (deg x))
  have read (z : Index T I) :
      Reads S (flag G T D B Y z) (touch G R (group T Y z)) := by
    rcases z with U | ⟨i, _ | _⟩
    · exact read_enter sub D U.val
    · exact read_leave G R (B i) (Y i) S
    · exact read_enter sub (B i) (Y i)
  obtain ⟨Q,choices,cost⟩ := choose d hd₁ S m _ bp size small univ
    (fun z => touch G R (group T Y z)) (flag G T D B Y) (charge T a d N (2^j) γ)
    (fun z _ => (touch_size deg (u.group_size w.dp nd z)).trans (count_exp two p).2)
    (fun x => (touch_count deg univ (group T Y) u.load x).trans (count_exp two p).1)
    (fun z _ => read z) (fun z _ => u.mean w.dp np gp w.small
      (fun _ _ he => (G.mem_star.mp he).2) miss z)
    (fun z _ => u.cap w.dp np gp w.small s.one z)
  have toD (x) : Q x ⊆ G.star D x := (choices x).1.trans (filter_subset_filter _ inter_subset_right)
  have incomingCost (U : Finset V) (hu : U ∈ T) :
      (∑ y ∈ U, ((incoming G Q y).card : ℝ)) ≤ pointRate d N (2^j) γ * U.card + err d := by
    apply le_trans (incoming_real G Q D toD U)
    have paid := cost (Sum.inl ⟨U,hu⟩) (mem_univ _)
    exact paid
  refine ⟨Q, ⟨fun x => (choices x).1, fun x => (choices x).2, ?_⟩, incomingCost,
    fun i => cost (.inr (i,true)) (mem_univ _), fun i => cost (.inr (i,false)) (mem_univ _)⟩
  intro x
  have bound := incomingCost _ (u.singles x)
  rw [sum_singleton, card_singleton, Nat.cast_one, mul_one] at bound
  have sr : pointRate d N (2^j) γ ≤ err d := s.small
  linarith only [bound,sr]

omit u
variable [DecidableEq E] {M : Fin (2^j) → Finset E}

theorem EraseAll.of_pick
    (e : EraseAll d N p j γ) (pick : Picked G A T d N j t (2^j) γ M)
    (tests : Tests G D T B Y c a d N p) (room : Room d θ γ) (w : Width d j)
    (gp : 0 < γ) (limit : l * 2 ^ j ≤ d) (high : γ * d / 2 ≤ t) (td : t ≤ d)
    (reg : ∀ x, (G.star A x).card = t)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ) :
    ∃ Q : V → Finset E, Erasure G (A \ univ.biUnion M) D (Round.missed G M) d Q ∧
        (∀ U ∈ T, (∑ y ∈ U, ((incoming G Q y).card : ℝ)) ≤
          pointRate d N (2^j) γ * U.card + err d) ∧
        (∀ i, (tally Q (enter G (B i) (Y i)) : ℝ) ≤ boundaryMean d N (2^j) (a i) γ + err d) ∧
        (∀ i, (tally Q (leave (B i) (Y i)) : ℝ) ≤ boundaryMean d N (2^j) (a i) γ + err d) := by
  refine e G _ D T _ B Y c a tests ?_ (pick.options w gp room limit high reg used) pick.missBound
  intro x
  exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans ((reg x).le.trans td)

theorem EraseAll.of_pick_side
    (e : EraseAll d N p j γ) (pick : Picked G A T d N j t (2^j) γ M)
    (tests : Tests G D T B Y c a d N p) (room : Room d θ γ) (w : Width d j)
    (gp : 0 < γ) (limit : l * 2 ^ j ≤ d) (high : γ * d / 2 ≤ t) (td : t ≤ d)
    (reg : ∀ x, (G.star A x).card = t)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ)
    (scale : CandidateScale d N j γ) :
    ∃ Q : V → Finset E, Erasure G (A \ univ.biUnion M) D (Round.missed G M) d Q ∧
        (∀ U ∈ T, (∑ y ∈ U, ((incoming G Q y).card : ℝ)) ≤
          pointRate d N (2^j) γ * U.card + err d) ∧
        (∀ i, (tally Q (enter G (B i) (Y i)) : ℝ) ≤ boundaryMean d N (2^j) (a i) γ + err d) ∧
        (∀ i, (tally Q (leave (B i) (Y i)) : ℝ) ≤ boundaryMean d N (2^j) (a i) γ + err d) ∧
        ∀ U ∈ T, (∑ x ∈ U, (incoming G Q x \ Q x).card) ≤ d := by
  obtain ⟨Q,er,inc,entering,leaving⟩ := e.of_pick pick tests room w gp limit high td reg used
  exact ⟨Q,er,inc,entering,leaving, fun U hu => scale.side U (tests.size U hu) (inc U hu)⟩

end
end MultiTotal.Stage
