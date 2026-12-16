import MultiFixedTrade.Parameters
import MultiReconcile.PackResult

/-!
# Stopping and path selection for Proposition 14.7

The multiplier z is the paper's δ′. The experiment uses the full
core both for the ceiling in each color and for the aggregate test.
The numerical proofs keep Λδ in the loss allowance. The last theorem
supplies the same parameter interface as MultiFixedTrade.Parameters.
-/

namespace TotalColoring.Selection.VacancyData

open Finset Real

/-- The terminal test of Proposition 14.7 at the exact displayed
threshold. Choosing h = log(40/3) gives its explicit exponential bound.
The uniform selection below also works with the coarser choice h = 1. -/
theorem printed_terminal_tail {P V C : Type} [Fintype P] [DecidableEq P]
    [DecidableEq V] [DecidableEq C] [Fintype C] {R : ℕ}
    (W : VacancyData P V C R) {B : BitTable P R} (cal : W.process.recipe.calibrated B)
    (U : Finset P) {δ m : ℝ} (dm : 0 ≤ δ*m)
    (bound : W.budgetConstant * (∑ p ∈ U, W.weight p) / W.degree ≤ 3*δ*m/10) :
    B.source.law.prob (fun x => ⌈4*δ*m⌉₊ ≤ W.schedule.openCount U x) ≤
      (3*exp 1/40)^(4*δ*m) := by
  have hp : 0 < (40/3:ℝ) := by norm_num
  have ht := (log_pos (by norm_num : (1:ℝ) < 40/3)).le
  have eq : 3*exp 1/40 = exp (1-log (40/3)) := by rw [exp_sub,exp_log hp]; ring
  refine (W.open_tail cal U ht bound _).trans ?_
  rw [eq,rpow_def_of_pos (exp_pos _),log_exp,exp_log hp,exp_le_exp]
  linarith only [dm,mul_le_mul_of_nonneg_left (Nat.le_ceil (4*δ*m)) ht]

end TotalColoring.Selection.VacancyData

/-! The terminal mass uses the actual larger side m. Only the width
in the exponential tail certificate is measured in units of 2μm.
The count 4δm and its mean bound 3δm/10 remain unchanged. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C I : Type} [Fintype I] [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R)

variable [DecidableEq I] {L δ : ℝ} {a : ℕ}

theorem printed_open_bounds {μ : ℕ} (mp : 0 < μ) (part core : I → Finset V) (width : I → ℝ)
    (lp : 1 ≤ L) (rd : Fintype.card C ≤ d) (support : D.RowSupport a)
    (small : ∀ i, ((part i).card : ℝ) ≤ 4002*L*d)
    (large : ∀ i, ((core i).card : ℝ) ≤ 4002*L*d)
    (few : ∀ x, (univ.filter fun i => x ∈ part i).card ≤ 1)
    (pairs : ∀ x, (univ.filter fun i => x ∈ core i).card ≤ 2)
    (away : ∀ i, Disjoint (core i) S)
    (low : ∀ i, 0.49*(d:ℝ) ≤ μ * width i)
    (size : ∀ i, ((core i).card : ℝ) ≤ 2*width i)
    (weight : ∀ i c, ∑ y ∈ core i, ∑ z, D.R c y z ≤ D.t*width i)
    (tp : 0 ≤ D.t) (budget : lambdaBeta T.epsilon T.gamma*D.t ≤ δ/10) :
    D.MultiOpenBounds h T (openPaths part core n) (openCount d δ width)
      (openMean L (lambdaBeta T.epsilon T.gamma) n) (δ/μ/2)
      (⌈4002*L*(d:ℝ)⌉₊ * (Fintype.card C * routeCap n a)) (2*(2*n+4)+2) := by
  have one : 1 ≤ d := (by decide : 1 ≤ 5).trans h.big
  have enough := Nat.le_ceil (4002*L*(d:ℝ))
  have card : 1 ≤ ⌈4002*L*(d:ℝ)⌉₊ := by
    have le : (d:ℝ) ≤ 4002*L*d := le_mul_of_one_le_left (Nat.cast_nonneg d)
      (by linarith only [lp])
    exact one.trans (Nat.cast_le.mp (le.trans enough))
  refine ⟨?_, fun p _ => open_reverse part core few pairs p, ?_⟩
  · exact D.open_load part core support _ (fun _ hp => D.multi_active_full h T hp) card
      (fun i => Nat.cast_le.mp ((small i).trans enough))
      (fun i => Nat.cast_le.mp ((large i).trans enough))
  · have nn : 0 ≤ lambdaBeta T.epsilon T.gamma := (D.multiProcess h T).budget_nn
    have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
    have colors : (Fintype.card C : ℝ) ≤ d := Nat.cast_le.mpr rd
    have cost {a b : ℝ} (h : a ≤ b * (2*(n:ℝ)+4)) (le : b ≤ 4002*L*d) :
        lambdaBeta T.epsilon T.gamma*a/d ≤ openMean L (lambdaBeta T.epsilon T.gamma) n := by
      rw [div_le_iff₀ pos]
      refine le_trans (mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_right le (by positivity))) nn) ?_
      unfold openMean
      exact le_of_eq (by ring)
    rintro (x | (⟨c,i⟩ | i))
    · refine .inl ⟨cost (open_vertex_mass part core n D x) (colors.trans ?_), le_rfl⟩
      exact le_mul_of_one_le_left pos.le (by linarith only [lp])
    · exact .inl ⟨cost (open_part_mass part core n D c i) (small i), le_rfl⟩
    have mpos : 0 < (μ:ℝ) := Nat.cast_pos.mpr mp
    have wn : 0 ≤ width i := by linarith only [size i, Nat.cast_nonneg (α := ℝ) (core i).card]
    have bound : 9/10*(d:ℝ) ≤ 2*(μ:ℝ)*width i := by linarith only [low i,pos]
    refine .inr ⟨2*(μ:ℝ)*width i,bound,?_,?_⟩
    · rw [div_le_iff₀ pos]
      have cap := open_core_mass part core n D i (away i) (size i) (weight i)
      refine le_trans (mul_le_mul_of_nonneg_left
        (cap.trans (mul_le_mul_of_nonneg_right colors (by positivity))) nn) ?_
      rw [show 3/10*(δ/μ/2)*(2*(μ:ℝ)*width i) = 3/10*δ*width i by field_simp]
      linarith only [mul_le_mul_of_nonneg_right budget (mul_nonneg wn pos.le)]
    · rw [show 4*(δ/μ/2)*(2*(μ:ℝ)*width i) = 4*δ*width i by field_simp]
      exact Nat.floor_le_ceil _

end
end TotalColoring.Oriented.System

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (degree : ∀ x, (G.star R x).card ≤ d)

variable {J : Type} [Fintype J] (part : J → Finset V)


variable {Z : Type} [Fintype Z] {H : SimpleGraph Z} [DecidableRel H.Adj]
    {O : Finset Z} {L : Finset (Finset Z)} {j : Z ↪ V} {w θ b₀ δ : ℝ} {a : ℕ}
    (link : X.Multilink H O L j w θ b₀) (T : (X.multiMenu link).Parameters a)

open TotalColoring.Selection

include spec p total small upper degree in
set_option maxHeartbeats 1700000 in
theorem PathEstimates.printed_openings
    (np : 1 ≤ N) (rd : Fintype.card C ≤ d)
    (size : ∀ i, ((part i).card : ℝ) ≤ 4002*(N:ℝ)*d)
    (few : Pairwise fun i j => Disjoint (part i) (part j))
    (tp : 0 ≤ z) (budget : lambdaBeta T.epsilon T.gamma*z ≤ δ/10) :
    X.MultiOpenBounds link T (openPaths (partSites I part) (coreSites J A B) m)
      (openCount d δ (coreSize J A B d)) (openMean N (lambdaBeta T.epsilon T.gamma) m) (δ/μ/2)
      (⌈4002*(N:ℝ)*d⌉₊ * (Fintype.card C * routeCap m ((1+⌈(N:ℝ)+2⌉₊)*d))) (2*(2*m+4)+2) := by
  refine X.printed_open_bounds link T p.mp _ _ _ (by exact_mod_cast np) rd (spec.support_of_reserve p upper degree)
    ?_ ?_ (part_once part few) (p.zones.core_once J) ?_ ?_ ?_ ?_ (by rwa [spec.names.1])
    (by rwa [spec.names.1])
  · rintro (i|i)
    · exact size i
    · simp only [partSites,Sum.elim_inr,card_empty,Nat.cast_zero]
      positivity
  · rintro (i|i)
    · simp only [coreSites,Sum.elim_inl,card_empty,Nat.cast_zero]
      positivity
    · exact Shortcut.core_size np upper i
  · rintro (i|i)
    · exact disjoint_left.mpr fun _ hv _ => notMem_empty _ hv
    · exact disjoint_left.mpr fun x hx hS => p.zones.out x hS i hx
  · rintro (i|i)
    · exact mul_le_mul_of_nonneg_right
        ((by norm_num : (0.49:ℝ) ≤ 1).trans (Nat.one_le_cast.mpr p.mp)) (Nat.cast_nonneg _)
    · have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr p.mp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.size i) mp.le)
      rw [show (μ:ℝ) * (8*(1/(10*(μ:ℝ)))*d) = 0.8*d by field_simp; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · rintro (i|i)
    · simp only [coreSites,coreSize,Sum.elim_inl,card_empty,Nat.cast_zero]
      positivity
    · exact p.zones.widthSize i
  · rintro (i|i) c
    · simp only [coreSites,coreSize,Sum.elim_inl,sum_empty]
      exact mul_nonneg (X.kernels c).factor_nn (Nat.cast_nonneg _)
    · exact spec.widthRow p total small i c

end
end MultiTotal.Shortcut

namespace TotalColoring.Flow

open Oriented.System Selection
noncomputable section

def contactScale (L : ℝ) := 6 + 3*(L+2)

/-- A terminal test can read the entire core. Its size and weighted
degree have constants depending on the extraction size L. -/
structure PrintedRunBudget (L θ ν δ ε g : ℝ) (n R d : ℕ) : Prop where
  cut : SmallCut θ d
  base : 1 ≤ L
  dp : 0 < δ
  growth : ∃ c e : ℕ, (∀ r ≤ d, HolderBounds L n r d c e) ∧
    ContactData.budgetThreshold R (Zones.growthExponent n R e) ν ε
      (lambdaBeta ε g) ((Zones.growthCoefficient n R (c+c) : ℝ)+1) (contactScale L) ≤ d ∧
    openThreshold n R (c+c) e (openMean L (lambdaBeta ε g) n) δ ≤ d

theorem printed_run_budget (ν ε g : ℝ) (n R : ℕ) {L θ δ : ℝ} (lp : 1 ≤ L) (tp : 0 < θ)
    (dp : 0 < δ) :
    ∃ D : ℕ, ∀ d ≥ D, PrintedRunBudget L θ ν δ ε g n R d := by
  obtain ⟨A,cut⟩ := small_cut tp
  obtain ⟨c,e,size⟩ := holder_sizes L n
  let d₁ := ContactData.budgetThreshold R (Zones.growthExponent n R e) ν ε
    (lambdaBeta ε g) ((Zones.growthCoefficient n R (c+c) : ℝ) + 1) (contactScale L)
  let d₂ := openThreshold n R (c+c) e (openMean L (lambdaBeta ε g) n) δ
  refine ⟨max A (max 1 (max d₁ d₂)),?_⟩
  intro d hd
  obtain ⟨a,b⟩ := max_le_iff.mp hd
  obtain ⟨one,rest⟩ := max_le_iff.mp b
  exact ⟨cut d a,lp,dp,c,e,size d one,max_le_iff.mp rest⟩

end
end TotalColoring.Flow

/-! The manuscript pays for terminal crowding separately. The auxiliary
screen budget therefore accounts only for collisions and transfers.
The tail parameter δ/(2μ) does not enter the stopping probability. -/

namespace TotalColoring.Flow

noncomputable section

theorem ScreenBudget.printed_pay {γ u z δ τ ε s a : ℝ} {n d r : ℕ}
    (h : ScreenBudget n d γ 0 ε u)
    (sp : 0 ≤ s) (sl : s ≤ 2) (tp : 0 ≤ τ) (ep : 0 < ε)
    (rate : s*r/d ≤ 1) (rd : r ≤ d) (up : 0 ≤ u) (an : 0 ≤ a)
    (le : a ≤ meetBound n γ) (budget : u*z ≤ δ/10) (zp : 0 ≤ z) :
    u / d * r * (u / d * (a + 3*z*d)) + s/d * (r*τ + ε/400*d) ≤
      τ + 3 * (u*δ) / 10 + ε / 100 := by
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr h.base
  have old := h.pay (a := a) sp sl tp ep rate rd up (by simpa using an) le
  have terminal : u / d * r * (u / d * (3*z*d)) ≤ 3*(u*δ)/10 := by
    calc
      _ ≤ u / d * d * (u / d * (3*z*d)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rd)
          (by positivity)) (by positivity)
      _ = 3*u*(u*z) := by field_simp
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left budget up]
  linarith only [old,terminal]

end
end TotalColoring.Flow

namespace MultiTotal.Walk

open TotalColoring.Flow TotalColoring.Selection TotalColoring.Oriented.System
noncomputable section

structure PrintedPrice (N d m a μ : ℕ) (γ θ z ν δ τ τ₁ ε g : ℝ) : Prop where
  tau : 0 ≤ τ
  dp : 0 < δ
  zp : 0 < z
  zl : z ≤ 1
  room : 2*τ + (selectionError a ε g + 1)*τ₁ + lambdaBeta ε g*δ ≤ ε/6
  budget : z = δ/(10*lambdaBeta ε g)
  avoid : AvoidScale d m γ ε
  screen : ScreenBudget m d (γ/20) 0 ε (lambdaBeta ε g)
  run : PrintedRunBudget N θ ν (δ/μ/2) ε g m a d
  meet : meetBound m (γ/20) ≤ d

variable {N d m a μ : ℕ} {γ θ z ν δ τ τ₁ ε g : ℝ}

theorem printed_price_threshold (mp : 0 < μ) (m : ℕ) (ν : ℝ) (np : 1 ≤ N) (gp : 0 < γ) (tp : 0 < θ)
    (ep : 0 < ε) (dp : 0 < δ) (tau : 0 ≤ τ) (zp : 0 < z) (zl : z ≤ 1)
    (room : 2*τ + (selectionError a ε g + 1)*τ₁ + lambdaBeta ε g*δ ≤ ε/6)
    (budget : z = δ/(10*lambdaBeta ε g))
    :
    ∃ B : ℕ, ∀ d ≥ B, PrintedPrice N d m a μ γ θ z ν δ τ τ₁ ε g := by
  obtain ⟨A,hA⟩ := Walk.avoid_scale m gp ep
  obtain ⟨B,hB⟩ := screen_budget m (by positivity : 0 < γ/20) ep
    (show (lambdaBeta ε g)^2 * (3*0) ≤ ε/400 by simpa using div_nonneg ep.le (by norm_num : (0:ℝ) ≤ 400))
  obtain ⟨C,hC⟩ := printed_run_budget ν ε g m a (by exact_mod_cast np : (1:ℝ) ≤ N)
    tp (by positivity : 0 < δ/μ/2)
  obtain ⟨D,hD⟩ := exists_nat_ge (meetBound m (γ/20))
  refine ⟨max (max A B) (max C D),?_⟩
  intro d hd
  exact ⟨tau,dp,zp,zl,room,budget,hA d (by omega),hB d (by omega),
    hC d (by omega),hD.trans (Nat.cast_le.mpr (by omega))⟩

end
end MultiTotal.Walk

namespace MultiTotal.Shortcut

open Walk Finset Filter
open scoped Classical
noncomputable section

structure PrintedSelectionScale (N d m n μ : ℕ) (γ ε κ δ τ τ₁ τ₂ w θ z ν : ℝ) : Prop where
  schedule : Holder.Prices d w θ ν τ₁
  price : Walk.PrintedPrice N d m (Holder.duration w) μ (γ/μ) θ z ν δ τ τ₁
    ((w^2)^2) (Graph.gain w)
  transfer : TransferScale N d n (γ/μ) (ε/μ) τ τ₂ κ ν θ w
  row : τ + 5*τ₁ ≤ 1/2
  mean : 2 * (100*w) ≤ ν / 4
  big : 20 ≤ κ*(8*(1/(10*(μ:ℝ)))*d)

open TotalColoring.Selection TotalColoring.Flow TotalColoring.Oriented.System

theorem printed_selection_scale {N m n μ : ℕ} {γ ε κ δ τ τ₁ τ₂ w θ z ν : ℝ}
    (gp : 0 < γ) (ep : 0 < ε) (mp : 0 < μ) (dp : 0 < δ)
    (np : 1 ≤ N) (hn : 0 < n)
    (target : Targets τ τ₂ κ ν θ (100*w))
    (schedule : ∀ᶠ d : ℕ in atTop, Holder.Prices d w θ ν τ₁)
    (row : τ + 5*τ₁ ≤ 1/2) (mean : 2*(100*w) ≤ ν/4)
    (zp : 0 < z) (zl : z ≤ 1)
    (room : 2*τ+(selectionError (Holder.duration w) ((w^2)^2) (Graph.gain w)+1)*τ₁ +
      lambdaBeta ((w^2)^2) (Graph.gain w)*δ ≤ (w^2)^2/6)
    (budget : z = δ/(10*lambdaBeta ((w^2)^2) (Graph.gain w)))
    (wp : 0 < w) :
    ∀ᶠ d : ℕ in atTop, PrintedSelectionScale N d m n μ γ ε κ δ τ τ₁ τ₂ w θ z ν := by
  have mpg : 0 < (μ:ℝ) := Nat.cast_pos.mpr mp
  have den := div_pos gp mpg
  obtain ⟨A,hA⟩ := target.prices den (div_pos ep mpg) (Nat.one_le_cast.mpr np) hn
  obtain ⟨B,hB⟩ := printed_price_threshold mp m ν np den target.cut (by positivity)
    dp target.pos.le zp zl room budget
  have kp := target.kp
  have pos : 0 < κ*(8*(1/(10*(μ:ℝ)))) := by positivity
  obtain ⟨C,hC⟩ := exists_nat_ge (20/(κ*(8*(1/(10*(μ:ℝ))))))
  filter_upwards [schedule,eventually_ge_atTop A,eventually_ge_atTop B,eventually_ge_atTop C]
    with d timing da db dc
  refine ⟨timing,hB d db,(hA d da).2,row,mean,?_⟩
  rw [← mul_assoc]
  exact (div_le_iff₀' pos).mp (hC.trans (Nat.cast_le.mpr dc))

end
end MultiTotal.Shortcut

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

section

variable {V I D : Type} [DecidableEq V] {A B : I → Finset V} {S : Finset V}

private def atCore (A B : I → Finset V) (x : V) (f : I → D) (empty : D) : D :=
  if h : ∃ i, x ∈ A i ∪ B i then f h.choose else empty

private theorem atCore_hit (a : Walk.Zones A B S) {i : I} {x : V}
    (hit : x ∈ A i ∪ B i) (f : I → D) (empty : D) : atCore A B x f empty = f i := by
  have h : ∃ i, x ∈ A i ∪ B i := ⟨i,hit⟩
  rw [atCore,dite_eq_left h]
  exact congrArg f (by_contra fun ne => disjoint_left.mp (a.dis _ _ ne) h.choose_spec hit)

private theorem atCore_out {x : V} (out : ¬∃ i, x ∈ A i ∪ B i) (f : I → D)
    (empty : D) : atCore A B x f empty = empty := by rw [atCore,dite_eq_right out]

end

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ η l T τ : ℝ} {X : System C S m T τ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z) (zp : 0 ≤ z)

local notation "Ω₀" => (fun i => A i ∪ B i)
local notation "W₀" => (fun i => width (A i) (B i))

/-- Each nonempty zone is one whole core. At a terminal of width m
the test counts the other paths against the ceiling of m/d. -/
def PathEstimates.whole (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z) (zp : 0 ≤ z) : X.Zones (3*X.t*d) where
  core y := atCore A B y Ω₀ ∅
  m y := atCore A B y W₀ (d:ℝ)
  k y := ⌈atCore A B y W₀ (d:ℝ) / d⌉₊
  same y x hx := by
    by_cases h : ∃ i, y ∈ A i ∪ B i
    · obtain ⟨i,hy⟩ := h
      rw [atCore_hit p.zones hy] at hx ⊢
      exact atCore_hit p.zones hx _ _
    rw [atCore_out h] at hx
    exact (notMem_empty _ hx).elim
  sameCap y x hx := by
    by_cases h : ∃ i, y ∈ A i ∪ B i
    · obtain ⟨i,hy⟩ := h
      rw [atCore_hit p.zones hy] at hx
      rw [atCore_hit p.zones hy,atCore_hit p.zones hx]
    rw [atCore_out h] at hx
    exact (notMem_empty _ hx).elim
  away y := by
    by_cases h : ∃ i, y ∈ A i ∪ B i
    · obtain ⟨i,hy⟩ := h
      rw [atCore_hit p.zones hy]
      exact disjoint_left.mpr fun x hx live => p.zones.out x live i hx
    rw [atCore_out h]
    exact disjoint_left.mpr fun _ hv _ => notMem_empty _ hv
  size y := by
    by_cases h : ∃ i, y ∈ A i ∪ B i
    · obtain ⟨i,hy⟩ := h
      rw [atCore_hit p.zones hy, atCore_hit p.zones hy]
      exact p.zones.widthSize i
    rw [atCore_out h,atCore_out h,card_empty,Nat.cast_zero]
    positivity
  cut c y := by
    by_cases h : ∃ i, y ∈ A i ∪ B i
    · obtain ⟨i,hy⟩ := h
      rw [atCore_hit p.zones hy, atCore_hit p.zones hy]
      exact spec.widthRow p total small i c
    rw [atCore_out h,atCore_out h,sum_empty]
    exact mul_nonneg (X.kernels c).factor_nn p.dp.le
  positive y := by
    apply Nat.ceil_pos.mpr
    apply div_pos _ p.dp
    by_cases h : ∃ i, y ∈ A i ∪ B i
    · obtain ⟨i,hy⟩ := h
      rw [atCore_hit p.zones hy]
      exact p.positive i
    rw [atCore_out h]
    exact p.dp
  budget y := by
    rw [mul_assoc (3*X.t)]
    have low := Nat.le_ceil (atCore A B y W₀ (d:ℝ) / d)
    have nn : 0 ≤ X.t := by rwa [spec.names.1]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' p.dp).mp low) (by positivity)

theorem PathEstimates.whole_bounds
    (upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d) :
    let F := spec.whole p total small zp
    (∀ y, F.core y = ∅ ∨ y ∈ F.core y) ∧
    (∀ y, (F.core y).card ≤ (1+⌈(N:ℝ)+2⌉₊)*d) ∧
    ∀ q, (F.cap q:ℝ) ≤ (N:ℝ)+2 := by
  intro F
  have bound (y : V) : F.core y = ∅ ∨ y ∈ F.core y := by
    change atCore A B y Ω₀ ∅ = ∅ ∨ y ∈ atCore A B y Ω₀ ∅
    by_cases h : ∃ i, y ∈ A i ∪ B i
    · obtain ⟨i,hy⟩ := h
      rw [atCore_hit p.zones hy]
      exact Or.inr hy
    exact Or.inl (atCore_out h _ _)
  have size (y : V) : (F.core y).card ≤ (1+⌈(N:ℝ)+2⌉₊)*d := by
    change (atCore A B y Ω₀ ∅).card ≤ _
    by_cases h : ∃ i, y ∈ A i ∪ B i
    · obtain ⟨i,hy⟩ := h
      rw [atCore_hit p.zones hy]
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      exact (upper i).trans (mul_le_mul_of_nonneg_right
        ((Nat.le_ceil _).trans (le_add_of_nonneg_left zero_le_one)) p.dp.le)
    rw [atCore_out h,card_empty]
    exact Nat.zero_le _
  refine ⟨bound,size,?_⟩
  intro q
  let y := q.2.2.1
  change (⌈atCore A B y W₀ (d:ℝ) / d⌉₊:ℝ) ≤ (N:ℝ)+2
  have cast : (N:ℝ)+2 = ((N+2:ℕ):ℝ) := by norm_num
  rw [cast,Nat.cast_le,Nat.ceil_le,← cast]
  apply (div_le_iff₀ p.dp).mpr
  by_cases h : ∃ i, y ∈ A i ∪ B i
  · obtain ⟨i,hy⟩ := h
    rw [atCore_hit p.zones hy]
    refine le_trans ?_ (upper i)
    exact max_le (Nat.cast_le.mpr (card_le_card subset_union_left))
      (Nat.cast_le.mpr (card_le_card subset_union_right))
  rw [atCore_out h]
  exact le_mul_of_one_le_left p.dp.le (by linarith only [Nat.cast_nonneg (α := ℝ) N])

theorem PathEstimates.whole_terminals {K : Trial V C m → Prop}
    (terminal : ∀ c y, ((testsAt m c (endsIn ((spec.whole p total small zp).core y))).filter K).card ≤
        (spec.whole p total small zp).k y)
    (i : I) (c : C) :
    ((testsAt m c (endsIn (A i ∪ B i))).filter K).card ≤ ⌈width (A i) (B i) / d⌉₊ := by
  by_cases h : ((testsAt m c (endsIn (A i ∪ B i))).filter K).Nonempty
  · obtain ⟨q,hq⟩ := h
    have mem : q.2.2.1 ∈ A i ∪ B i := (mem_filter.mp (mem_filter.mp hq).1).2.2
    have test := terminal c q.2.2.1
    change ((testsAt m c (endsIn (atCore A B q.2.2.1 Ω₀ ∅))).filter K).card ≤
      ⌈atCore A B q.2.2.1 W₀ (d:ℝ) / d⌉₊ at test
    rw [atCore_hit p.zones mem,atCore_hit p.zones mem] at test
    exact test
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

end
end MultiTotal.Shortcut

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype I] [Fintype J] [Fintype P]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R) (F : D.Zones b) (H : Transfers V C)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n)) (k : J → ℕ)

theorem printed_real_run (steps : (D.multiProcess h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core t : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.multi_cost h T (b := b) + (∑ i, T.sigma i) / d * t ≤ τ + 3 * core / 10 + small)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ err)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (sets : ∀ i, Y i ⊆ (D.multiMenu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (transfer : let W := D.multiProcess h T
                ∀ i, ∀ v ∈ Y i, ∑ p ∈ (W.graph.incident v).filter
                  (fun p => ¬H.safe p), W.weight p ≤ t)
    (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t₀ θ' ν a L δ E₀ m H₀ : ℝ} (le : t₀ ≤ θ') (cut : 0 < t₀)
    (tiny : 2 * t₀ ≤ 1) (cutEq : (d : ℝ) * t₀ ^ 16 = 1)
    (rows : ∀ v, ∑ s, weight s v ≤ 1)
    (ha : 0 ≤ a) (mass : ∀ s, ∑ v ∈ S, weight s v ≤ a * d)
    (mean : (∑ i, T.sigma i) * a ≤ ν / 4)
    (numbers : (D.multiProcess h T).TailNumbers τ₁ θ' ν a L δ E₀ m H₀)
    {K L₀ M N a₀ u u' : ℕ}
    (parts : ∀ s, (univ.filter fun v => weight s v ≠ 0).card ≤ M)
    (touches : ∀ v, (univ.filter fun s => weight s v ≠ 0).card ≤ N)
    (support : D.RowSupport K)
    (size : ∀ p ∈ (D.multiProcess h T).active, (F.core p.2.2.1).card ≤ L₀)
    {U₀ : ℝ} (pos₀ : 0 ≤ U₀) (maskMass : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ U₀ * d)
    (vertices : ∀ v ∈ (D.multiMenu h).real, (readers univ Y v).card ≤ a₀)
    (loads : ∀ i, (U i ∩ (D.multiProcess h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.multiProcess h T).active, (readers univ U p).card ≤ u')
    {c e : ℕ} (supportSize : K ≤ c * d ^ e)
    (coreSize : L₀ + 2 * N * M * Fintype.card C ≤ c * d ^ e)
    (colors : Fintype.card C ≤ c * d ^ e) (testSize : a₀ ≤ c * d ^ e)
    (loadSize : max u (M * (Fintype.card C * routeCap n K)) ≤ c * d ^ e)
    (uses : u' + 2 * N ≤ c * d ^ e)
    (large : ContactData.budgetThreshold R (Zones.growthExponent n R e) ν T.epsilon
      (lambdaBeta T.epsilon T.gamma) ((Zones.growthCoefficient n R c : ℝ) + 1) U₀ ≤ d)
    {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η) (threshold : openThreshold n R c e μ η ≤ d)
    (caps : ∀ i, OpenCap d (k i) μ η
      (lambdaBeta T.epsilon T.gamma * (∑ p ∈ U i, full S D.weights p) / d)) :
    let E := realContacts S n weight nn t₀ θ' ν le numbers.pos.le
    let W := D.multiProcess h T
    let K := D.multi_survivors h T F H E
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table K Y U k x ∧
        (∀ c s, E.load K c s E.θ x ≤ E.ν) ∧
        (∀ c y, ((testsAt n c (endsIn (F.core y))).filter (fun p => K p x)).card ≤ F.k y) ∧
        (∀ p, K p x → H.safe p ∧ 0 < full S D.weights p) ∧
        ∀ p q, K p x → K q x → q ≠ p →
          (q.1 = p.1 → Disjoint (visits p) (visits q)) ∧
          ∀ e ∈ jumpsOf p, ∀ i, ¬StoppedWalk.sameEdge e.1 e.2
            (q.2.2.2.2 i).1 (q.2.2.2.2 i).2 := by
  intro E W K'
  have hd : 1 ≤ d := (by decide : 1 ≤ 5).trans h.big
  have growth := Zones.screenedLimit_growth_real n R hd supportSize coreSize colors
    testSize loadSize uses
  have risk := Zones.screened_risk n R hd supportSize coreSize colors testSize loadSize uses
  have counts := D.multi_real_counts h T F Y U E (fun _ => rfl) cut.le parts touches roots
    support size sets vertices loads reverseLoads
  have tails := D.multi_real_tails h T weight nn le numbers.pos.le cut mass numbers
  have dp : 0 < (d : ℝ) := W.positive
  refine D.multi_contact_run h T F H E Y U k steps htau endtime nonneg scale fine pos enough
    miss roots sets transfer tails counts (l := U₀ * d) (m := a * d) ?_ ?_
  · refine E.budget_of_threshold W F.inspect cut tiny numbers.pos
      (by positivity) (by positivity) rows ?_ ?_ ?_ (mul_le_of_le_one_left dp.le
        numbers.cost.size) (B := U₀) le_rfl cutEq growth (Nat.cast_le.mpr large)
    · intro col s
      exact (D.multi_real_charge_mass h T weight nn le numbers.pos.le col s θ').trans (mass s)
    · change (∑ i, T.sigma i) / (d : ℝ) * (a * d) ≤ ν / 4
      exact le_trans (le_of_eq (by field_simp)) mean
    · exact fun p => (D.multi_real_mask_mass h T F p).trans (maskMass p)
  · intro i
    obtain ⟨t, m', ht, bound, tail⟩ := openThreshold_spec hμ hη threshold (caps i)
    refine ⟨t, m', ht, ?_, tail.trans risk⟩
    refine le_trans ?_ bound
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun p _ => ((D.multiMenu h).weight_bound p).2)) W.budget_nn) dp.le

end
end TotalColoring.Oriented.System

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

private theorem printed_waiting_hit {V C I : Type} {n : ℕ} (S : Finset V)
    (ends : C → Finset V) (Y : I → Finset (Site V C n)) {i : I} {p : Site V C n}
    (hp : p ∈ waitingTests S ends Y i) :
    p ∈ Y i ∧ ∃ v ∈ S, p = Sum.inl v ∧ ∀ c, v ∉ ends c :=
  mem_filter.mp hp

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype I] [Fintype J] [Fintype P]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R) (F : D.Zones b) (H : Transfers V C)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n)) (k : J → ℕ)

set_option maxHeartbeats 2400000 in
theorem printed_waiting (ends : C → Finset V)
    (steps : (D.multiProcess h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core t : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.multi_cost h T (b := b) + (∑ i, T.sigma i) / d * t ≤ τ + 3 * core / 10 + small)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ err)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (sets : ∀ i, Y i ⊆ (D.multiMenu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (transfer : ∀ i, ∀ v ∈ S, Sum.inl v ∈ Y i → (∀ c, v ∉ ends c) →
      D.multi_transferMass h T H v ≤ t)
    (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t₀ θ' ν a L δ E₀ m H₀ : ℝ} (le : t₀ ≤ θ') (cut : 0 < t₀)
    (tiny : 2 * t₀ ≤ 1) (cutEq : (d : ℝ) * t₀ ^ 16 = 1)
    (rows : ∀ v, ∑ s, weight s v ≤ 1)
    (ha : 0 ≤ a) (mass : ∀ s, ∑ v ∈ S, weight s v ≤ a * d)
    (mean : (∑ i, T.sigma i) * a ≤ ν / 4)
    (numbers : (D.multiProcess h T).TailNumbers τ₁ θ' ν a L δ E₀ m H₀)
    {K L₀ M N a₀ u u' : ℕ}
    (parts : ∀ s, (univ.filter fun v => weight s v ≠ 0).card ≤ M)
    (touches : ∀ v, (univ.filter fun s => weight s v ≠ 0).card ≤ N)
    (support : D.RowSupport K)
    (size : ∀ p ∈ (D.multiProcess h T).active, (F.core p.2.2.1).card ≤ L₀)
    {U₀ : ℝ} (pos₀ : 0 ≤ U₀) (maskMass : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ U₀ * d)
    (vertices : ∀ v ∈ (D.multiMenu h).real, (readers univ Y v).card ≤ a₀)
    (loads : ∀ i, (U i ∩ (D.multiProcess h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.multiProcess h T).active, (readers univ U p).card ≤ u')
    {c e : ℕ} (supportSize : K ≤ c * d ^ e)
    (coreSize : L₀ + 2 * N * M * Fintype.card C ≤ c * d ^ e)
    (colors : Fintype.card C ≤ c * d ^ e) (testSize : a₀ ≤ c * d ^ e)
    (loadSize : max u (M * (Fintype.card C * routeCap n K)) ≤ c * d ^ e)
    (uses : u' + 2 * N ≤ c * d ^ e)
    (large : ContactData.budgetThreshold R (Zones.growthExponent n R e) ν T.epsilon
      (lambdaBeta T.epsilon T.gamma) ((Zones.growthCoefficient n R c : ℝ) + 1) U₀ ≤ d)
    {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η) (threshold : openThreshold n R c e μ η ≤ d)
    (caps : ∀ i, OpenCap d (k i) μ η
      (lambdaBeta T.epsilon T.gamma * (∑ p ∈ U i, full S D.weights p) / d))
    : ∃ K, D.MultiRun h T F H Y U k ends weight ν θ' K := by
  let Y' := waitingTests S ends Y
  have sub (i : I) : Y' i ⊆ Y i := waitingTests_sub S ends Y i
  have sets' (i : I) : Y' i ⊆ (D.multiMenu h).real ∧ ((Y' i).card : ℝ) ≤ d :=
    ⟨Subset.trans (sub i) (sets i).1, (Nat.cast_le.mpr (card_le_card (sub i))).trans (sets i).2⟩
  have readers' (v) (hv : v ∈ (D.multiMenu h).real) : (readers univ Y' v).card ≤ a₀ :=
    (waitingTests_readers S ends Y v).trans (vertices v hv)
  have reduced : let W := D.multiProcess h T
                 ∀ i, ∀ v ∈ Y' i, ∑ p ∈ (W.graph.incident v).filter
                   (fun p => ¬H.safe p), W.weight p ≤ t := by
    intro W i v hv
    obtain ⟨hit, y, live, rfl, out⟩ := printed_waiting_hit S ends Y hv
    exact transfer i y live hit out
  obtain ⟨table, cal, z, good, light, terminal, allowed, separate⟩ :=
    D.printed_real_run h T F H Y' U k steps htau endtime nonneg scale fine pos enough
      (fun i v hv => miss i v (sub i hv)) roots sets' reduced weight nn le cut tiny cutEq rows ha mass mean numbers
      parts touches support size pos₀ maskMass readers' loads reverseLoads supportSize coreSize
      colors testSize loadSize uses large hμ hη threshold caps
  let W := D.multiProcess h T
  let E := realContacts (C := C) S n weight nn t₀ θ' ν le numbers.pos.le
  let keep := D.multi_survivors h T F H E
  let P₀ := fun p => keep p z
  have Z₀ : D.Pack H P₀ := ⟨allowed, separate⟩
  have sel (p) (hp : P₀ p) : W.schedule.selected R z p := hp.2.1
  exact ⟨P₀,Z₀,table,z,keep,rfl,cal,good,sel,terminal,nn,t₀,le,numbers.pos.le,light⟩

end
end TotalColoring.Oriented.System

/-! Apply the waiting theorem with core loss parameter Λδ.
Both the per-color ceiling and the total terminal test use full cores. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction Flow
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)

variable {I : Type} [Fintype I] (T : (D.multiMenu h).Parameters R) {L ν δ b : ℝ}
    (F : D.Zones b) (H : Transfers V C)
    (U : I → Finset (Trial V C n)) (k : I → ℕ)

set_option maxHeartbeats 3200000 in
theorem printed_choose_paths (ends : C → Finset V)
    (steps : (D.multiProcess h T).SmallSteps)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    (tp : 0 ≤ τ) (rd : Fintype.card C ≤ d)
    {core : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (pos : 0 ≤ D.interaction + b)
    (enough : D.multi_cost h T (b := b) +
      (∑ i, T.sigma i) / d * (Fintype.card C * τ + T.epsilon / 400 * d) ≤
        τ + 3 * core / 10 + T.epsilon / 100)
    (miss : ∀ v ∈ (D.multiMenu h).real,
      (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ T.epsilon / 100)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (size : ∀ y, (F.core y).card ≤ (1+⌈L+2⌉₊)*d)
    (mask : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ contactScale L * d)
    (loss : ∀ v ∈ S, (∀ c, v ∉ ends c) →
      D.multi_transferMass h T H v ≤ Fintype.card C * τ + T.epsilon / 400 * d)
    (mean : 2 * (100*w) ≤ ν / 4) (contact : D.MultiContactReady h T ν)
    (support : D.RowSupport ((1+⌈L+2⌉₊)*d))
    (numbers : PrintedRunBudget L θ ν δ T.epsilon T.gamma n R d)
    (bounds : D.MultiOpenBounds h T U k (openMean L (lambdaBeta T.epsilon T.gamma) n) δ
      (⌈4002*L*(d:ℝ)⌉₊ * (Fintype.card C * routeCap n ((1+⌈L+2⌉₊)*d))) (2*(2*n+4)+2))
    : ∃ K, D.MultiRun h T F H (tests C n j X G (constraint G d θ X A)) U k ends
      (MultiTotal.First.Contacts.light G d θ X A j) ν θ K := by
  obtain ⟨c,e,poly,large,threshold⟩ := numbers.growth
  obtain ⟨t,le,cut,tiny,cutEq⟩ := numbers.cut
  obtain ⟨L',δ',E,m,H₀,tail⟩ := contact
  obtain ⟨nn,mass,rows,_⟩ := h.contacts.light_bounds j S (by have := h.big; omega) h.ht
  have mass_nn : 0 ≤ 100 * w := mul_nonneg (by norm_num) h.pos
  have up : (∑ i, T.sigma i) * (100*w) ≤ ν / 4 :=
    (mul_le_mul_of_nonneg_right (D.multi_sigma_bound h T) mass_nn).trans mean
  have mp : 0 ≤ openMean L (lambdaBeta T.epsilon T.gamma) n := by
    have lp := numbers.base
    have hp : 0 ≤ L := zero_le_one.trans lp
    have bn : 0 ≤ lambdaBeta T.epsilon T.gamma := (D.multiProcess h T).budget_nn
    unfold openMean
    positivity
  have p := poly _ rd
  have base : 0 ≤ L := zero_le_one.trans numbers.base
  have grow : c*d^e ≤ (c+c)*d^e := by rw [add_mul]; omega
  have increase : (1+⌈L+2⌉₊)*d + 2*d*(100*d^2)*Fintype.card C ≤ (c+c)*d^e := by
    rw [add_mul c c]
    exact Nat.add_le_add p.supportSize ((Nat.le_add_left _ _).trans p.coreSize)
  exact D.printed_waiting h T F H (tests C n j X G (constraint G d θ X A)) U k ends
    steps tp endtime nonneg
    scale (by linarith only : T.epsilon / 100 + T.epsilon / 100 ≤ T.epsilon / 50)
    pos enough (fun i v hv => miss v ((h.test_size i).1 hv))
    roots h.test_size (fun _ v hv _ out => loss v hv out)
    (MultiTotal.First.Contacts.light G d θ X A j) nn le cut tiny cutEq rows mass_nn mass up tail
    h.light_parts h.light_touches support (fun q _ => size q.2.2.1)
    (by unfold contactScale; positivity) mask (fun v _ => h.test_load v)
    bounds.loads bounds.reverseLoads (p.supportSize.trans grow) increase
    (p.colors.trans grow) (p.testSize.trans grow) (p.loadSize.trans grow) (p.uses.trans grow)
    large mp numbers.dp threshold bounds.caps

end
end TotalColoring.Oriented.System

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (degree : ∀ x, (G.star R x).card ≤ d)

variable {J : Type} [Fintype J] (part : J → Finset V)


variable {Z : Type} [Fintype Z] {H : SimpleGraph Z} [DecidableRel H.Adj]
    {O : Finset Z} {L : Finset (Finset Z)} {j : Z ↪ V} {w θ b₀ δ : ℝ} {a : ℕ}
    (link : X.Multilink H O L j w θ b₀) (T : (X.multiMenu link).Parameters a)

open TotalColoring.Selection

open TotalColoring.Extraction
variable {ν : ℝ} (price : PrintedPrice N d m a μ (γ/μ) θ z ν δ τ τ₁ T.epsilon T.gamma)

include spec p total small upper degree price in
set_option maxHeartbeats 2400000 in
theorem PathEstimates.run_printed (M : System.Transfers V C) (ends : C → Finset V)
    (np : 1 ≤ N) (rd : Fintype.card C ≤ d)
    (size : ∀ i, ((part i).card : ℝ) ≤ 4002*(N:ℝ)*d)
    (few : Pairwise fun i j => Disjoint (part i) (part j))
    (absent : ∀ x ∈ S, ((X.absent x).card : ℝ) ≤ Stage.allowance d)
    (steps : (X.multiProcess link T).SmallSteps)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    (mean : 2 * (100*w) ≤ ν / 4) (contact : X.MultiContactReady link T ν)
    (loss : ∀ v ∈ S, (∀ c, v ∉ ends c) →
      X.multi_transferMass link T M v ≤ Fintype.card C * τ + T.epsilon / 400 * d) :
    ∃ K, X.MultiRun link T (spec.whole p total small price.zp.le) M
      (System.tests C m j O H (constraint H d θ O L))
      (openPaths (partSites I part) (coreSites J A B) m) (openCount d δ (coreSize J A B d))
      ends (First.Contacts.light H d θ O L j) ν θ K := by
  have gp := p.gp
  have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr p.mp
  have den := div_pos gp mp
  have edge : X.p = 100/((γ/μ)*d) := by
    rw [spec.names.2.1,div_mul_eq_mul_div,div_div_eq_mul_div]
  have zp := price.zp
  have dp : 0 < d := Nat.cast_pos.mp p.dp
  have plus : 0 ≤ X.interaction + 3*X.t*d := by
    rw [interaction,spec.names.2.1,spec.names.1]
    positivity
  have lp : 0 < lambdaBeta T.epsilon T.gamma := by
    have ep := T.epsilon_pos
    have gp' := T.gamma_pos
    unfold lambdaBeta
    positivity
  have bound : lambdaBeta T.epsilon T.gamma*z ≤ δ/10 := by
    rw [price.budget]
    exact le_of_eq (by field_simp)
  have opens := spec.printed_openings p total small upper degree part link T np rd size few price.zp.le bound
  have top : X.interaction ≤ meetBound m ((γ/μ)/20) := by
    rw [interaction,edge,show 100/((γ/μ)*d) = 5/((γ/μ)/20*d) by field_simp; ring]
    exact price.screen.encounters rd
  have cost := price.screen.printed_pay (a := X.interaction)
    (X.multi_sigma_nn link T) (X.multi_sigma_bound link T)
    price.tau T.epsilon_pos (X.multi_rate link T) rd lp.le
    (by rw [interaction,edge]; positivity) top bound price.zp.le
  obtain ⟨roots,coreSize,cap⟩ := spec.whole_bounds p total small price.zp.le upper
  refine X.printed_choose_paths link T (spec.whole p total small price.zp.le) M _ _ ends steps endtime price.tau rd
    (mul_nonneg lp.le price.dp.le) price.room plus ?_ ?_ roots coreSize ?_ loss mean contact
    (spec.support_of_reserve p upper degree) price.run opens
  · rw [spec.names.1]
    exact cost
  · intro y hy
    change y ∈ S.map (embed V C (TotalColoring.Oriented.Route V m)) at hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    rw [show (X.multiMenu link).missedAt (embed V C (TotalColoring.Oriented.Route V m) x) =
      X.absent x from X.multiMissing link x hx]
    exact price.screen.few (X.multi_sigma_nn link T) (X.multi_sigma_bound link T) (absent x hx)
  intro q
  have meet := top.trans price.meet
  have one : (1:ℝ) ≤ d := by exact_mod_cast dp
  let F := spec.whole p total small price.zp.le
  change 1 + (X.interaction + 3*X.t*d*(F.cap q:ℝ)) ≤ _
  rw [contactScale]
  have lim : X.t*(F.cap q:ℝ) ≤ (N:ℝ)+2 :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (spec.names.1.le.trans price.zl)).trans (cap q)
  linarith only [one,meet,mul_le_mul_of_nonneg_right lim p.dp.le]

end
end MultiTotal.Shortcut

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (degree : ∀ x, (G.star R x).card ≤ d)

variable {J : Type} [Fintype J] (part : J → Finset V)

variable {Z : Type} [Fintype Z] {H : SimpleGraph Z} [DecidableRel H.Adj]
    {O : Finset Z} {L : Finset (Finset Z)} {j : Z ↪ V} {w θ b₀ δ : ℝ} {a : ℕ}
    (link : X.Multilink H O L j w θ b₀) (T : (X.multiMenu link).Parameters a)

open TotalColoring.Selection

open TotalColoring.Extraction
variable {ν : ℝ} (price : PrintedPrice N d m a μ (γ/μ) θ z ν δ τ τ₁ T.epsilon T.gamma)

variable {b ρ g κ : ℝ} {e : V → Option I} {W : Finset (Finset V)} {n : ℕ} {h : X.Screen}

include spec p total small upper degree price in
set_option maxHeartbeats 3200000 in
theorem PathEstimates.select_printed
    (np : 1 ≤ N) (rd : Fintype.card C ≤ d)
    (size : ∀ i, ((part i).card : ℝ) ≤ 4002*(N:ℝ)*d)
    (few : Pairwise fun i j => Disjoint (part i) (part j))
    (absent : ∀ x ∈ S, ((X.absent x).card : ℝ) ≤ Stage.allowance d)
    (steps : (X.multiProcess link T).SmallSteps)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    (mean : 2 * (100*w) ≤ ν / 4) (contact : X.MultiContactReady link T ν)
    (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (tiny : 2*η ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (checks : ActiveTests G R A B W)
    (near : h.near = First.Contacts.near H d θ O L j)
    (move : Shortcut.Transfers G R U S A B e u ρ g κ ν W (First.Contacts.light H d θ O L j) n h) :
    Shortcut.Picked G R U S A B e u ρ g κ ν W n h H O L j part θ δ T.epsilon := by
  obtain ⟨tab,x,Y,law,pos,safe,swaps,first,parity,sets,sites,dis,ind,prior,avg⟩ := move
  let M : System.Transfers V C := ⟨X.multi_protectEnds link (ends S x),used x,
    insertPairs G R ∅ u (extra A B (remain (actual G R u))) x⟩
  have loss (v) (hv : v ∈ S) (out : ∀ c, v ∉ ends S x c) :
      X.multi_transferMass link T M v ≤ Fintype.card C * τ + T.epsilon / 400 * d :=
    X.multi_guard_transfer link T M h near x rfl avg v hv out
      (spec.avoid_chosen_active p inputs tiny room checks link M price.avoid rd law x pos safe swaps sets sites
        rfl rfl v hv)
  obtain ⟨K,run⟩ := spec.run_printed p total small upper degree part link T price M (ends S x) np rd size few absent
    steps endtime mean contact loss
  have sep := run.separated h near rfl dis ind
  obtain ⟨_,_,_,tiny⟩ := link.contacts.light_bounds j S (by have := link.big; omega) link.ht
  refine ⟨tab,x,Y,law,pos,safe,swaps,first,parity,sets,sites,dis,ind,prior,avg,M,K,rfl,rfl,run.1,
    run.counts,?_,fun _ hv => sep.painted hv,fun _ _ adj => sep.proper adj,
    run.light tiny prior,run.test_waiting⟩
  obtain ⟨_,_,_,keep,rfl,_,_,_,terminal,_⟩ := run
  exact spec.whole_terminals p total small price.zp.le terminal
/-! Give each live vertex its missing color if it has one.
The actual switches realize the labels used in the conflict,
weight and vacancy tests. The estimates on both switches
hold for these same matchings. -/

include spec p total small upper degree price in
set_option maxHeartbeats 3200000 in
theorem PathEstimates.recolor_printed
    (np : 1 ≤ N) (rd : Fintype.card C ≤ d)
    (size : ∀ i, ((part i).card : ℝ) ≤ 4002*(N:ℝ)*d)
    (few : Pairwise fun i j => Disjoint (part i) (part j))
    (absent : ∀ x ∈ S, ((X.absent x).card : ℝ) ≤ Stage.allowance d)
    (steps : (X.multiProcess link T).SmallSteps)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    (mean : 2 * (100*w) ≤ ν / 4) (contact : X.MultiContactReady link T ν)
    (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (tiny : 2*η ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (checks : ActiveTests G R A B W)
    (near : h.near = First.Contacts.near H d θ O L j)
    (move : Shortcut.Transfers G R U S A B e u ρ g κ ν W (First.Contacts.light H d θ O L j) n h) :
    Shortcut.Recolored G R U S A B e u ρ g κ ν W n h H O L j part θ δ T.epsilon := by
  have picked := spec.select_printed p total small upper degree part link T price np rd size few absent
    steps endtime mean contact inputs tiny room checks near move
  have nn := (link.contacts.light_bounds j S (by have := link.big; omega) link.ht).1
  exact picked.recolor spec p link.incl nn

end
end MultiTotal.Shortcut

/-! Proposition 14.7 from the extraction with z = δ/(10Λ).
The following applications adapt MultiTests.ActiveEarly, ActiveRestore,
Numbers, Join, Host and Theorem. We use the active matching family
and reserve from the packing in MultiReconcile.PackResult. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I J Z : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {r : ℕ} {U : Fin r → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d n N μ : ℕ} {u γ η τ₁ τ z l w b : ℝ} {X : System (Fin r) S m (τ₁/d) τ}
    [Fintype Z] [Fintype J] {P : Layout V E I J}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {θ δ ν ρ g κ : ℝ} {e : V → Option I}
    {W : Finset (Finset V)} {h : X.Screen}

set_option maxHeartbeats 3200000 in
theorem PathEstimates.finish_printed
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (sites : ActiveSites G R A B P W d N)
    (link : X.Multilink H O L j w θ (Stage.menuMiss d))
    (schedule : Holder.Prices d w θ ν τ₁)
    (price : Walk.PrintedPrice N d m (Holder.duration w) μ (γ/μ) θ z ν δ τ τ₁
      ((w^2)^2) (Graph.gain w))
    (np : 1 ≤ N) (pal : (1-Graph.gain w/4)*d ≤ r) (rd : r ≤ d)
    (absent : ∀ x ∈ S, ((X.absent x).card : ℝ) ≤ Stage.allowance d)
    (mean : 2 * (100*w) ≤ ν / 4)
    (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (tiny : 2*η ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (near : h.near = First.Contacts.near H d θ O L j)
    (move : Shortcut.Transfers G R U S A B e u ρ g κ ν W (First.Contacts.light H d θ O L j) n h)
    (init : Initial G U A B P d γ η) (sc : ChangesScale m d γ) :
    Shortcut.Completed G R U A B P S H O L j d η g κ δ θ ((w^2)^2) ν := by
  obtain ⟨T,eq,eg,steps,last,tail⟩ := schedule.schedule link pal rd
  have high : Fintype.card (Fin r) ≤ d := by rwa [Fintype.card_fin]
  rw [← eq]
  refine Recolored.early (spec.recolor_printed p total small sites.upper sites.degree P.part link T
    (by rw [eq,eg]; exact price) np high sites.size sites.dis absent steps last mean tail inputs
    tiny room sites.avoid near move) init (Nat.cast_pos.mp p.dp) high spec.avoid sites.watch sc

end
end MultiTotal.Shortcut

/-! A single application to the expanded graph. The graph estimates
and the bounds from the balanced coloring are hypotheses. The path system is fixed. No
screen, transfer, trial outcome or final matching is supplied. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I J Z D : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {r : ℕ} {U : Fin r → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d n N μ : ℕ} {u γ η τ₁ τ z l w b : ℝ} {X : System (Fin r) S m (τ₁/d) τ}
    [Fintype Z] [Fintype J] {P : Layout V E I J}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {θ δ ν ρ g κ : ℝ} {e : V → Option I}
    {W : Finset (Finset V)} {M : Graph V D} {a : ℕ} {ε L₀ : ℝ}

open TotalColoring.StoppedWalk

local notation "E₀" => assign S (coreMass G R A B u) ε
local notation "Q" => reserve A B (actual G R u)

set_option maxHeartbeats 3200000 in
theorem PathEstimates.early_printed
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (sites : ActiveSites G R A B P W d N)
    (contacts : First.Contacts H d w O L)
    (incl : ∀ x ∈ O, j x ∈ S)
    (neighbor : ∀ x ∈ O, ∃ Z ∈ W, (O.filter (H.Adj x)).map j ⊆ Z)
    (inc : ∀ v, (W.filter fun Y => v ∈ Y).card ≤ d+2)
    (size : ∀ Y ∈ W, (Y.card : ℝ) ≤ 4002*N*d)
    (blocked : ∀ c, ∀ Y ∈ W, ((misses G U S c ∩ Y).card : ℝ) ≤ Stage.menuMiss d)
    (scale : PrintedSelectionScale N d m (Walk.flowLength (γ/μ) L₀ a) μ γ ε κ δ τ τ₁
      (2048*10^8/L₀) w θ z ν)
    (np : 1 ≤ N) (pal : (1-Graph.gain w/4)*d ≤ r) (rd : r ≤ d) (half : d ≤ 2*r)
    (low : (γ/μ)*d/5 ≤ u)
    (inputs : Shortcut.PathInputs G U R A B S u η d (neighborsCost d))
    (tiny : 2*η ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (ep : 0 < ε) (spare : (μ:ℝ)*(2*η*d) ≤ ε*u/2)
    (lp : 0 < L₀) (hp : 0 < a) (loss : SmallLoss d a γ L₀ l (neighborsCost d) μ)
    (Y : M.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Y.hit c x)
    (spread : ∀ c, Energy (Q) (S.filter fun x => ¬ Y.hit c x ∧ E₀ x = none) a d (10^8) (γ/μ) L₀ ∧
        ∀ i, ((S.filter fun x => ¬ Y.hit c x ∧ E₀ x = some i).card:ℝ) ≤ 2*10^8)
    (few : ∀ v ∈ S, (Y.freeCount v : ℝ) ≤ Stage.allowance d)
    (rare : ∀ i, (∑ x ∈ S.filter (fun x => E₀ x = some i), (Y.freeCount x : ℝ)) ≤
      κ*(1/(10*(μ:ℝ)))*d)
    (init : Initial G U A B P d γ η) (sc : ChangesScale m d γ) :
    Shortcut.Completed G R U A B P S H O L j d η (10^8) κ δ θ ((w^2)^2) ν := by
  have link := spec.multilink contacts incl scale.schedule scale.row neighbor blocked
  let screen := contacts.screen j X incl link.big scale.row link.ht link.pos link.tiny
  have laws (c) := p.match_law (inputs.matching c) (inputs.occupied c) (inputs.gap c) tiny room
  obtain ⟨k,t,q,bound⟩ := scale.transfer
  obtain ⟨nn,mass,rows,point⟩ := contacts.light_bounds j S (Nat.cast_pos.mp p.dp) link.ht
  have cost := bound r rd half u low (misses G U S) S W (First.Contacts.light H d θ O L j)
    ⟨inc,size,blocked,nn,mass,rows,point⟩
  have move := p.move inputs laws spec.separate spec.avoid ep spare lp hp loss Y hit spread
    few rare scale.big screen cost
  exact spec.finish_printed p total small sites link scale.schedule scale.price np pal rd
    (spec.absent_bound hit few) scale.mean inputs tiny room rfl move init sc
/-! Proposition 14.7 on the expanded graph. The estimates use the
same reserve and the given balanced matchings. The proof constructs
the stopped path system, both selections and the final coloring. -/

variable {H₀ Z₀ K : Finset E} {O₀ X₀ : Finset V} {home : V → Option I}
    {σ n₀ k β a₀ t loss₀ α : ℝ}

local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C₀" => (fun i => A i ∪ B i)

set_option maxHeartbeats 4200000 in
theorem Data.alternating_printed
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (sites : ActiveSites G R A B P W d N)
    (contacts : First.Contacts H d w O L)
    (incl : ∀ x ∈ O, j x ∈ S)
    (neighbor : ∀ x ∈ O, ∃ Z ∈ W, (O.filter (H.Adj x)).map j ⊆ Z)
    (inc : ∀ v, (W.filter fun Y => v ∈ Y).card ≤ d+2)
    (size : ∀ Y ∈ W, (Y.card : ℝ) ≤ 4002*N*d)
    (blocked : ∀ c, ∀ Y ∈ W, ((misses G U S c ∩ Y).card : ℝ) ≤ Stage.menuMiss d)
    (scale : PrintedSelectionScale N d m (Walk.flowLength (γ/μ) L₀ a) μ γ ε κ δ τ τ₁
      (2048*10^8/L₀) w θ z ν)
    (np : 1 ≤ N) (pal : (1-Graph.gain w/4)*d ≤ r) (rd : r ≤ d) (half : d ≤ 2*r)
    (inputs : Shortcut.PathInputs G U R A B S u η d (neighborsCost d))
    (stop : StopScale d μ m γ l η (neighborsCost d) σ z n₀ k β a₀ t (τ₁/d) τ loss₀)
    (window : Window (C₀) (Q) S S X₀ home d N n₀ k μ l₀ β η)
    (tr : Transfer G H₀ Z₀ K R S O₀ (C₀) (Q) d μ N k β α γ u)
    (compare : Comparison G R H₀ (C₀) X₀ home d u N n₀ l₀)
    (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ c, Disjoint (U c) R)
    (ep : 0 < ε) (spare : (μ:ℝ)*(2*η*d) ≤ ε*u/2)
    (lp : 0 < L₀) (hp : 0 < a) (loss : SmallLoss d a γ L₀ l (neighborsCost d) μ)
    (Y : M.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Y.hit c x)
    (spread : ∀ c, Energy (Q) (S.filter fun x => ¬ Y.hit c x ∧ E₀ x = none) a d (10^8) (γ/μ) L₀ ∧
        ∀ i, ((S.filter fun x => ¬ Y.hit c x ∧ E₀ x = some i).card:ℝ) ≤ 2*10^8)
    (few : ∀ v ∈ S, (Y.freeCount v : ℝ) ≤ Stage.allowance d)
    (rare : ∀ i, (∑ x ∈ S.filter (fun x => E₀ x = some i), (Y.freeCount x : ℝ)) ≤
      κ*(1/(10*(μ:ℝ)))*d)
    (init : Initial G U A B P d γ η) (sc : ChangesScale m d γ) :
    Shortcut.Completed G R U A B P S H O L j d η (10^8) κ δ θ ((w^2)^2) ν := by
  obtain ⟨X₁,spec⟩ := p.paths inputs stop window tr compare total small dis avoid
  have low : (γ/μ)*d/5 ≤ u := by
    refine le_trans ?_ p.base
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self p.gp.le (Nat.one_le_cast.mpr p.mp)) p.dp.le) (by norm_num)
  exact spec.early_printed p total small sites contacts incl neighbor inc size blocked scale np pal rd half
    low inputs stop.tiny stop.room ep spare lp hp loss Y hit spread few rare init sc

end
end MultiTotal.Shortcut

namespace MultiTotal.Physical

open Expand Shortcut Walk Finset Graph GroupBalance Matrix
open TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I J Z D₀ W₀ F : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype W₀] [Fintype F] [Fintype D₀] [DecidableEq W₀]
    {G : Graph V E} {R : Finset E} {r : ℕ} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u γ η τ₁ τ z l w : ℝ} [Fintype Z] [Fintype J] {P : Shortcut.Layout V E I J}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {θ δ ν κ : ℝ} {W : Finset (Finset V)} {M : Graph W₀ F} {a : ℕ}
    {ε L₀ η₀ t₀ : ℝ} {K₀ : Finset F} {j₀ : ↥K₀ ↪ E} {f : V → W₀}

open TotalColoring.StoppedWalk

local notation "E₀" => assign S (coreMass G R A B u) ε
local notation "Q" => Shortcut.reserve A B (actual G R u)

variable {H₀ Z₀ K : Finset E} {O₀ X₀ : Finset V} {home : V → Option I}
    {σ n₀ k β a₀ t loss₀ α : ℝ}

local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C₀" => (fun i => A i ∪ B i)

set_option maxHeartbeats 5500000 in
theorem Start.restore_printed
    (p : Shortcut.Data G R A B S d γ u l μ)
    (D : Graph W₀ D₀) (Y : M.Painting (Fin r)) (F₀ : PairedParts W₀)
    (sides : Finset (Finset W₀))
    (h : Start G R S f K₀ j₀ D Y F₀ sides (E₀) d N u γ (κ*(1/(10*(μ:ℝ)))*d))
    (counts : UseCounts f K₀ j₀ Y F₀ sides A B P γ η₀ η d)
    (margin : Margins d r γ η₀ η)
    (cover : ∀ Z ∈ W, ∃ X ∈ insert ∅ (watch D (S.image f) sides),
      ∃ X' ∈ insert ∅ (watch D (S.image f) sides), (Z ∩ S).image f ⊆ X ∪ X')
    (large : GroupBalance.Scale N d γ η₀ η)
    (big : 1000*μ*(1+L₀)/γ^2 ≤ N)
    (cap : κ*(1/(10*(μ:ℝ))) ≤ 1)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (sites : ActiveSites G R A B P W d N)
    (contacts : First.Contacts H d w O L)
    (incl : ∀ x ∈ O, j x ∈ S)
    (neighbor : ∀ x ∈ O, ∃ Z ∈ W, (O.filter (H.Adj x)).map j ⊆ Z)
    (inc : ∀ v, (W.filter fun Y => v ∈ Y).card ≤ d+2)
    (size : ∀ Y ∈ W, (Y.card : ℝ) ≤ 4002*N*d)
    (scale : PrintedSelectionScale N d m (Walk.flowLength (γ/μ) L₀ a) μ γ ε κ δ τ τ₁
      (2048*10^8/L₀) w θ z ν)
    (np : 1 ≤ N) (pal : (1-Graph.gain w/4)*d ≤ r) (rd : r ≤ d) (half : d ≤ 2*r)
    (stop : StopScale d μ m γ l η (neighborsCost d) σ z n₀ k β a₀ t (τ₁/d) τ loss₀)
    (window : Shortcut.Window (C₀) (Q) S S X₀ home d N n₀ k μ l₀ β η)
    (tr : Shortcut.Transfer G H₀ Z₀ K R S O₀ (C₀) (Q) d μ N k β α γ u)
    (compare : Shortcut.Comparison G R H₀ (C₀) X₀ home d u N n₀ l₀)
    (ep : 0 < ε) (spare : (μ:ℝ)*(2*η*d) ≤ ε*u/2)
    (lp : 0 < L₀) (hp : 0 < a) (loss : SmallLoss d a γ L₀ l (neighborsCost d) μ)
    (tp : 0 < t₀) (enough : 4/t₀ ≤ n₀)
    (budget : t₀ + 2*(100/(γ/μ))^2*k + 200*(n₀/l₀)*ε/(γ/μ) ≤ 1/L₀)
    (length : a = duration (γ/μ) ((t₀*β)^2/(16*n₀))) (sc : ChangesScale m d γ) :
    ∃ B' : M.Painting (Fin r),
      Balanced D (S.image f) sides Y F₀ (lift S f (importance (Q) (E₀) d a (γ/μ) L₀))
        d γ η₀ η B' ∧
      Shortcut.Completed G R (classes K₀ j₀ B') A B P S H O L j d η (10^8) κ δ θ ((w^2)^2) ν := by
  have ret : ∀ x ∈ S, E₀ x = none → ((Q) ^ (2*a)) x x ≤ 1/(L₀*d) := by
    rw [length]
    exact p.returns window tr compare lp tp ep.le enough budget
  obtain ⟨B',good,Y',hit,lim,rare',spread⟩ :=
    balance (e := E₀) p h.names h.iso h.live D Y F₀ sides h.out half h.inside h.host
      h.sep h.parts h.near np large
      lp hp big ret h.old h.few h.rare cap
  obtain ⟨init,inputs,blocked⟩ := counts.initial (u := u) h.names h.iso h.live good margin
    p.zones h.adj cover
  exact ⟨B',good,p.alternating_printed total small sites contacts incl neighbor inc size blocked scale np
    pal rd half inputs stop window tr compare (separate K₀ j₀ B') (avoid K₀ j₀ B' h.unused)
    ep spare lp hp loss Y' hit spread lim rare' init sc⟩

end
end MultiTotal.Physical

namespace MultiTotal.Tests

open Expand Shortcut Walk Finset Graph GroupBalance
open TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

structure PrintedCosts (N d r μ p j m a : ℕ)
    (θ ξ η₁ t₁ z₀ η b l n₀ k β α ε κ δ τ τ₁ w q z ν σ a₀ t loss₀ L₀ t₀ : ℝ) : Prop where
  rows : Rows.Scale μ N d p θ z₀ ξ η₁ t₁ b l
  cut : Regions.Scale μ N d p j z₀ (20*z₀) n₀ k β α b
  margin : Margins d r (20*z₀) η b
  large : GroupBalance.Scale N d (20*z₀) η b
  big : 1000*μ*(1+L₀)/(20*z₀)^2 ≤ N
  cap : κ*(1/(10*(μ:ℝ))) ≤ 1
  small : 4*b ≤ 8*(1/(10*(μ:ℝ)))*z
  scale : PrintedSelectionScale N d m (Walk.flowLength (20*z₀/μ) L₀ a) μ (20*z₀) ε κ δ τ τ₁
    (2048*10^8/L₀) w q z ν
  np : 1 ≤ N
  pal : (1-Graph.gain w/4)*d ≤ r
  rd : r ≤ d
  half : d ≤ 2*r
  stop : StopScale d μ m (20*z₀) l b (neighborsCost d) σ z n₀ k β a₀ t (τ₁/d) τ loss₀
  ep : 0 < ε
  eb : 4*b ≤ ε
  bound : 4*(4*b*d/ε)+Stage.allowance d ≤ κ*(1/(10*(μ:ℝ)))*d
  spare : (μ:ℝ)*(2*b*d) ≤ ε*(4*z₀*d)/2
  lp : 0 < L₀
  hp : 0 < a
  loss : SmallLoss d a (20*z₀) L₀ l (neighborsCost d) μ
  tp : 0 < t₀
  enough : 4/t₀ ≤ n₀
  budget : t₀ + 2*(100/(20*z₀/μ))^2*k + 200*(n₀/(1/(10*(μ:ℝ))))*ε/(20*z₀/μ) ≤ 1/L₀
  length : a = duration (20*z₀/μ) ((t₀*β)^2/(16*n₀))
  sc : ChangesScale m d (20*z₀)

end
end MultiTotal.Tests

namespace MultiTotal.Tests

open Physical Finset Graph TotalColoring.Host Inputs Restriction Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    (Z : Finset V) (L : Finset (Finset V))

local notation "S" => live C G N d
local notation "f" => (fun x : ↥(vertices C G N d) => B.project (Subtype.val x))
local notation "H" => Support.graph (C.support G Q reg) B
local notation "K" => ground C G Q
local notation "T" => vertices C G N d
local notation "A₀" => A C G N d
local notation "B₀" => Physical.B C G N d
local notation "G₀" => expanded C G Q

open Accounting

variable [Fintype I] {r j m a m₀ : ℕ}
    {ξ η₁ t₁ z₀ η b l n₀ k β α ε κ δ τ τ₁ w q z ν σ a₀ t loss₀ L₀ t₀ : ℝ}

set_option maxHeartbeats 6800000 in
theorem from_printed_conclusion (p₀ : Conclusion R r j m₀ z₀ η b)
    (regularity : ∀ x, G.deg x = d) (hm : (G.padHost C.pads Q).mu ≤ μ)
    (labels : R.ExactLabels) (virt : R.W = G.virt C.pads Q) (eq : R.N = N)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (bounds : G.PadBounds P N d) (ready : Ready N d)
    (shape : Rows.Shape C G μ N d η₁ ξ)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (ne : ∀ i, (P.part i).Nonempty)
    (limit : ∀ i w, ((B.shore (C.Aux G N d) i w).card:ℝ) ≤ b*d)
    (small : ∀ i, C.pads.opposite i ≠ i → Inputs.weight C G d i ≤ η)
    (gap : Regions.Gap C G N d k α)
    (ub : ∀ i, ((Regions.cores C G N d i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (ct : First.Contacts G.underlying d w Z L)
    (incl : ∀ x ∈ Z, orig C G N d x ∈ S)
    (keep : ∀ x ∈ Z, ∀ y ∈ Z, G.underlying.Adj x y → ∃ e ∈ G.keptEdges P, G.Joins e x y)
    (s : PrintedCosts N d r μ p j m a θ ξ η₁ t₁ z₀ η b l n₀ k β α ε κ δ τ τ₁ w q z ν σ a₀
      t loss₀ L₀ t₀) :
    Outcome R Z L r j z₀ η b κ δ q w ν := by
  obtain ⟨u,O,res,tot,p,load,chosen⟩ := Rows.reserve_painting R p₀ regularity hm labels pads
    shape cap s.rows ne s.ep s.eb s.bound
  obtain ⟨win,tr,cmp⟩ := Regions.cut_inputs R res p regularity bounds pads gap labels eq limit s.cut
  obtain ⟨M,D,F,h,bnd,g,P₀,pair,start,counts⟩ :=
    Chosen.initial R pads chosen ne virt bounds ready regularity limit small
  have spare : (μ:ℝ)*(2*b*d) ≤ ε*u/2 := by
    have low : 4*z₀*d ≤ (u:ℝ) := by linarith only [p.base]
    exact s.spare.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low s.ep.le)
      (by norm_num))
  obtain ⟨Y,good,done⟩ := Start.restore_printed p (H) (coloring h.family (K)) P₀ (sides B N)
    start counts s.margin (cover B Q reg) s.large s.big s.cap load s.small
    (sites B Q reg bounds s.np ub O) ct incl (neighbor C G Q Z keep)
    (incidence C G Q reg) (size C G Q reg bounds s.np ub)
    s.scale s.np s.pal s.rd s.half s.stop win tr cmp s.ep spare s.lp s.hp s.loss
    s.tp s.enough s.budget s.length s.sc
  exact ⟨u,O,res,tot,_,M,D,F,h,bnd,g,P₀,pair,start,counts,_,Y,good,done⟩

end
end MultiTotal.Tests

namespace MultiTotal.Graph.Extraction

open Accounting Finset Division Division.Frame Prepare Inputs Selection TotalColoring.Host
open scoped Classical
noncomputable section

@[instance_reducible] private def printedTargetIndex {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (X : G.Extraction d n N m α r a β γ) : Fintype X.later.idx := inferInstance

private theorem printed_contacts_for {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (X : G.Extraction d n N m α r a β γ) (L : X.later.Tests)
    (ft : Fintype X.later.idx) (h : 3*rate N n ≤ 100*r) :
    First.Contacts G.underlying d r ((X.later.absorb L).exterior G d)
      (@Absorption.targets V E X.later.idx ft _ (X.later.absorb L) G _ d X.A) := by
  have eq : ft = printedTargetIndex X := Subsingleton.elim _ _
  subst ft
  exact Tests.contacts X L h

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj]
    {N d n m μ j e r m₁ a : ℕ} {α : ℕ → ℝ} {β γ w c₀ θ η τ₀ g b z₀ : ℝ}
    {ξ t₁ l n₀ β₁ ε κ δ τ τ₁ q z ν σ a₀ t loss₀ L₀ t₀ : ℝ}
    (X : G.Extraction d n N m α w c₀ β γ) (L : X.later.Tests)

local notation "Z₀" => X.later.absorb L

set_option maxHeartbeats 650000 in
theorem printed_early_on_host (Z : X.Host L μ j g (3*b) θ η τ₀)
    (labels : Z.built.setup.ExactLabels) (first : Conclusion Z.built.setup r j e z₀ η b)
    (reg : ∀ x, G.deg x = d) (ready : Ready N d)
    (c : Cutoffs N n) (parts : X.later.FixedPartBounds c L c₀ (fixedScale μ))
    (rate_bound : 3*rate N n ≤ η) (contacts : 3*rate N n ≤ 100*w)
    (hr : 100*w ≤ 1) (ha : c₀ ≤ 1/10000) (tc : c.θ ≤ θ)
    (init : c₀ ≤ ξ) (later : 2*c.θ ≤ ξ)
    (tp : 0 < θ) (tl : θ ≤ 1) (ep : 0 < η) (el : η ≤ 1)
    (large : 1 ≤ Real.sqrt η*d) (room : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b)
    (s : Tests.PrintedCosts N d r μ (⌈400/τ₀⌉₊+8) j m₁ a θ ξ η t₁ z₀ η b l n₀ γ β₁ β
      ε κ δ τ τ₁ w q z ν σ a₀ t loss₀ L₀ t₀) :
    Tests.Outcome Z.built.setup ((Z₀).exterior G d) ((Z₀).targets G d X.A)
      r j z₀ η b κ δ q w ν := by
  have eq : Z.built.setup.N = N :=
    Nat.eq_of_mul_eq_mul_right X.positive Z.built.values.size
  refine Tests.from_printed_conclusion Z.built.setup _ _ first reg Z.mult labels Z.built.virtual eq
    Z.pads (X.pad_bounds L c parts hr ha) ready (Rows.shape X L parts rate_bound init later)
    (X.group_point L c parts tc) (Rows.part_nonempty X L) ?_ (weight_small X L rate_bound)
    (Regions.extraction_gap X L) (Tests.upper X L c) (printed_contacts_for X L inferInstance contacts)
    (Tests.incl X L) (Tests.neighbor_kept X L) s
  intro i side
  exact Physical.shore_cap Z.packing _ i s.rows.mp X.positive tp tl ep el
    (X.group_weight L rate_bound i) large room side

end
end MultiTotal.Graph.Extraction

namespace MultiTotal.Graph.Extraction

open Accounting Finset Division Division.Frame Prepare Inputs Selection TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj]
    {N d n m μ j e r m₁ a : ℕ} {α : ℕ → ℝ} {β γ w c₀ θ η τ₀ g b z₀ : ℝ}
    {ξ t₁ l n₀ β₁ ε κ δ τ τ₁ q z ν σ a₀ t loss₀ L₀ t₀ : ℝ}
    (X : G.Extraction d n N m α w c₀ β γ) (L : X.later.Tests)

local notation "Z₀" => X.later.absorb L

set_option maxHeartbeats 4800000 in
theorem proposition_14_7_printed
    (c : Cutoffs N n) (parts : X.later.FixedPartBounds c L c₀ (fixedScale μ))
    (p₀ : Parameters μ N j g (3*b) η θ z₀ β γ)
    (np : 8 ≤ N)
    (scale : Scale (⌈400/τ₀⌉₊+8) (exponent e j) μ N j d g b η θ z₀ β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : G.mu ≤ μ) (ready : Ready N d)
    (big : 100*μ ≤ d)
    (small : c₀ ≤ 1/(100*μ:ℝ)) (tiny : 2*c.θ ≤ 1/(100*μ:ℝ))
    (hp : 0 < τ₀) (target : (r:ℝ) ≤ (1-20*z₀)*d+2)
    (rate_bound : 3*rate N n ≤ η) (contacts : 3*rate N n ≤ 100*w)
    (hr : 100*w ≤ 1) (ha : c₀ ≤ 1/10000) (tc : c.θ ≤ θ)
    (init : c₀ ≤ ξ) (later : 2*c.θ ≤ ξ)
    (tp : 0 < θ) (tl : θ ≤ 1) (ep : 0 < η) (el : η ≤ 1)
    (large : 1 ≤ Real.sqrt η*d) (room : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b)
    (s : Tests.PrintedCosts N d r μ (⌈400/τ₀⌉₊+8) j m₁ a θ ξ η t₁ z₀ η b l n₀ γ β₁ β
      ε κ δ τ τ₁ w q z ν σ a₀ t loss₀ L₀ t₀) :
    ∃ Z : X.Host L μ j g (3*b) θ η τ₀,
      Z.built.setup.ExactLabels ∧ Tests.Outcome Z.built.setup ((Z₀).exterior G d) ((Z₀).targets G d X.A)
      r j z₀ η b κ δ q w ν := by
  obtain ⟨Z,h,p⟩ := X.proposition_14_3_active L c parts r p₀ np tp rate_bound scale degree reg
    odd mult ready big hr ha small tiny tc hp target
  exact ⟨Z,h,X.printed_early_on_host L Z h p reg ready c parts rate_bound contacts hr ha tc
    init later tp tl ep el large room s⟩

end
end MultiTotal.Graph.Extraction

/-! The multiplier is chosen before the walk length and the degree
threshold. We use the interval and extraction proofs of MultiResidual
with the printed loss allowance in the selection step. -/

namespace MultiTotal.Residual

open TotalColoring.Selection TotalColoring.Flow TotalColoring.Oriented.System

/-- After w is fixed, δ can be made arbitrarily small. -/
def PrintedLimit (w δ : ℝ) : Prop :=
  let Λ := lambdaBeta ((w^2)^2) (Graph.gain w)
  Λ*δ < (w^2)^2/6 ∧ δ ≤ 10*Λ

theorem printed_limit {w e : ℝ} (wp : 0 < w) (ep : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ e ∧ PrintedLimit w δ := by
  let Λ := lambdaBeta ((w^2)^2) (Graph.gain w)
  have gp : 0 < Graph.gain w := by unfold Graph.gain; positivity
  have lp : 0 < Λ := by unfold Λ lambdaBeta; positivity
  obtain ⟨δ,dp,lim⟩ := exists_between
    (show 0 < min e (min (((w^2)^2/6)/Λ) (10*Λ)) by positivity)
  simp only [lt_min_iff] at lim
  exact ⟨δ,dp,lim.1.le,(lt_div_iff₀' lp).mp lim.2.1,lim.2.2.le⟩

private theorem printed_tolerances {w δ b : ℝ} (a : ℕ) (wp : 0 < w) (dp : 0 < δ)
    (bp : 0 < b) (limit : PrintedLimit w δ) :
    ∃ z τ τ₁ : ℝ, 0 < z ∧ z ≤ 1 ∧ 0 < τ ∧ 0 < τ₁ ∧ τ₁ ≤ b ∧ τ + 5*τ₁ ≤ 1/2 ∧
      2*τ+(selectionError a ((w^2)^2) (Graph.gain w)+1)*τ₁ +
        lambdaBeta ((w^2)^2) (Graph.gain w)*δ ≤ (w^2)^2/6 ∧
      z = δ/(10*lambdaBeta ((w^2)^2) (Graph.gain w)) := by
  let Λ := lambdaBeta ((w^2)^2) (Graph.gain w)
  let x := selectionError a ((w^2)^2) (Graph.gain w)+1
  let y := (w^2)^2/6 - Λ*δ
  have gp : 0 < Graph.gain w := by unfold Graph.gain; positivity
  have lp : 0 < Λ := by unfold Λ lambdaBeta; positivity
  have xp : 0 < x := by unfold x selectionError lambdaSeven lambdaBeta; positivity
  have yp : 0 < y := sub_pos.mpr limit.1
  let τ := min (1/4) (y/4)
  let q := min b (min (1/20) (y/2/x))
  have ht : τ ≤ 1/4 ∧ τ ≤ y/4 := le_min_iff.mp (le_refl τ)
  have hq : q ≤ b ∧ q ≤ 1/20 ∧ q ≤ y/2/x := by rw [← le_min_iff, ← le_min_iff]
  refine ⟨δ/(10*Λ),τ,q,by positivity,?_,by unfold τ; positivity,by unfold q; positivity,
    hq.1,by linarith only [ht.1,hq.2.1],?_,rfl⟩
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact limit.2
  · change 2*τ+x*q + Λ*δ ≤ _
    have tt := ht.2
    have qq := (le_div_iff₀' xp).mp hq.2.2
    unfold y at tt qq
    linarith only [tt,qq]

end MultiTotal.Residual

namespace MultiTotal.Residual

open Filter Shortcut TotalColoring.Selection TotalColoring.Flow TotalColoring.Oriented.System

structure PrintedCostBounds (N μ j : ℕ)
    (θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H : ℝ) : Prop where
  mp : 0 < μ
  np : 1 ≤ N
  zp : 0 < z₀
  ztop : 20*z₀ ≤ 1/2
  palette : 20*z₀ ≤ Graph.gain w/4
  bp : 0 < b
  en : 0 ≤ η
  grouped : 2*θ ≤ 0.004*z₀
  paired : ξ ≤ 0.0005
  rep : 2*b ≤ 1/(10*(μ:ℝ))
  gain : 4*η/(20*z₀) < 5*b
  mass : 2*η < b
  area : 0 < n
  kp : 0 ≤ k
  beta : 0 < β
  alpha : 0 < α
  param : 1000*(μ:ℝ)*β = k*α
  tiny : 82*(μ:ℝ)*β ≤ k/4
  first : n+67*(μ:ℝ)*β ≤ N
  second : n+67*(μ:ℝ)*β ≤ 8*n
  fourth : 2*b*(n/(1/(10*(μ:ℝ)))) ≤ k/4
  few : n/(1/(10*(μ:ℝ))) ≤ j
  big : 1000*μ*(1+L)/(20*z₀)^2 ≤ N
  cap : κ*(1/(10*(μ:ℝ))) ≤ 1
  small : 4*b ≤ 8*(1/(10*(μ:ℝ)))*z
  ep : 0 < ε
  eb : 4*b ≤ ε
  bound : 4*(4*b/ε) < κ*(1/(10*(μ:ℝ)))
  spare : (μ:ℝ)*(2*b) ≤ ε*(4*z₀)/2
  lp : 0 < L
  ap : 0 < A
  enough : 4/A ≤ n
  budget : A + 2*(100/(20*z₀/μ))^2*k + 200*(n/(1/(10*(μ:ℝ))))*ε/(20*z₀/μ) ≤ 1/L
  dp : 0 < δ
  stop : 0 < z
  top : z ≤ 1
  hp : 0 < H
  tail : Real.exp (-(H*z)) ≤ τ/4
  base : 10*(H+1)*A ≤ τ₁
  stopCost : 10*(H+1)*k*(100*(μ:ℝ)/(20*z₀)) ≤ τ
  target : Walk.Targets τ (2048*10^8/L) κ ν q (100*w)
  menu : TailBase w q ν
  entry : τ₁ ≤ entryCap menu
  row : τ + 5*τ₁ ≤ 1/2
  room : 2*τ+(selectionError (Holder.duration w) ((w^2)^2) (Graph.gain w)+1)*τ₁ +
    lambdaBeta ((w^2)^2) (Graph.gain w)*δ ≤ (w^2)^2/6
  price : z = δ/(10*lambdaBeta ((w^2)^2) (Graph.gain w))

variable {N μ j : ℕ} {θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H : ℝ}
    (s : PrintedCostBounds N μ j θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H)

include s in
theorem PrintedCostBounds.selection (m a : ℕ) (ha : 0 < a) :
    ∀ᶠ d : ℕ in atTop, PrintedSelectionScale N d m (Walk.flowLength (20*z₀/μ) L a) μ
      (20*z₀) ε κ δ τ τ₁ (2048*10^8/L) w q z ν := by
  have gp : 0 < 20*z₀ := mul_pos (by norm_num) s.zp
  have pos := div_pos gp (Nat.cast_pos.mpr s.mp)
  have cp : 0 < τ₁ :=
    (mul_pos (mul_pos (by norm_num) (add_pos s.hp zero_lt_one)) s.ap).trans_le s.base
  obtain ⟨D,schedule⟩ := (Holder.prices s.menu).choose_spec.2 τ₁ cp s.entry
  exact printed_selection_scale gp s.ep s.mp s.dp s.np (Walk.flowLength_pos pos s.lp ha) s.target
    (eventually_atTop.2 ⟨D,schedule⟩) s.row s.menu.mean s.stop s.top s.room s.price
    s.menu.wp

end MultiTotal.Residual

namespace MultiTotal.Residual

open Filter Shortcut

variable {N μ j : ℕ} {θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H : ℝ}
    (s : PrintedCostBounds N μ j θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H)

include s in
theorem PrintedCostBounds.balance :
    ∀ᶠ d : ℕ in atTop, GroupBalance.Scale N d (20*z₀) η b := by
  have large : 1 ≤ (μ:ℝ) := Nat.one_le_cast.mpr s.mp
  have low : 1/(10*(μ:ℝ)) ≤ 1/10 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [large])
  have tiny : 4*η/(20*z₀) < 1/4 := by linarith only [s.gain,s.rep,low]
  have small : 5*b < 1/2 := by linarith only [s.rep,low]
  exact eventually_atTop.2 (GroupBalance.scale N _ _ _ tiny small)

set_option maxHeartbeats 1400000 in
include s in
theorem PrintedCostBounds.threshold (p : ℕ) :
    ∃ (m a : ℕ) (σ : ℝ), ∀ᶠ d : ℕ in atTop,
      ∀ r : ℕ, (1-Graph.gain w/4)*d ≤ (r:ℝ) → r ≤ d → d ≤ 2*r →
        Tests.PrintedCosts N d r μ p j m a θ ξ η (d*(Real.log d)^3) z₀ η b ((Real.log d)^4)
          n k β α ε κ δ τ τ₁ w q z ν σ (A/d) (((A*β)^2/(16*n))/d) (τ/4) L A := by
  have gp : 0 < 20*z₀ := mul_pos (by norm_num) s.zp
  obtain ⟨m,σ,stop⟩ := stopping_threshold s.mp gp s.rep s.stop s.top s.target.pos s.hp
    s.tail s.ap s.area s.beta s.kp s.enough s.base s.stopCost
  let a := Walk.duration (20*z₀/μ) ((A*β)^2/(16*n))
  have ha : 0 < a := by unfold a Walk.duration; omega
  have top : 20*z₀ ≤ 1 := by linarith only [s.ztop]
  have en : η ≤ 0.8*(1/(10*(μ:ℝ))) := by linarith only [s.mass,s.en,s.rep]
  have eb : η ≤ b := by linarith only [s.mass,s.en]
  refine ⟨m,a,σ,?_⟩
  filter_upwards [rows_scale N p s.mp s.zp top s.bp en s.en eb s.grouped s.paired,
    region_scale p s.mp s.np s.beta s.alpha s.zp gp s.area s.bp.le s.rep s.param s.tiny
      s.first s.second s.fourth s.few, margins s.bp s.en s.gain s.mass, s.balance,
    s.selection m a ha, stop, allowance s.bound, small_loss a μ (20*z₀) L]
    with d rows cut margin large schedule stopping bound loss
  intro r pal rd half
  refine ⟨rows,cut,margin r half,large,s.big,s.cap,s.small,schedule,s.np,pal,rd,half,
    stopping.1,s.ep,s.eb,bound,?_,s.lp,ha,loss,s.ap,s.enough,s.budget,rfl,stopping.2⟩
  linarith only [mul_le_mul_of_nonneg_right s.spare (Nat.cast_nonneg (α := ℝ) d)]

include s in
theorem PrintedCostBounds.dyadic (f l : ℕ) (lp : 1 ≤ l) (wide : 40*z₀ ≤ Graph.gain w/4) :
    ∃ (m a : ℕ) (σ : ℝ), ∀ᶠ d : ℕ in atTop,
      ∃ (r p u : ℕ), r+p = d+2 ∧ p = 2^(u+l) ∧ 2 ≤ p ∧
        20*z₀*d ≤ (p:ℝ) ∧ (p:ℝ) < 2*(20*z₀)*d ∧ (p:ℝ) ≤ d/100 ∧
        (r:ℝ) ≤ (1-20*z₀)*d+2 ∧
        Tests.PrintedCosts N d r μ f j m a θ ξ η (d*(Real.log d)^3) z₀ η b ((Real.log d)^4)
          n k β α ε κ δ τ τ₁ w q z ν σ (A/d) (((A*β)^2/(16*n))/d) (τ/4) L A := by
  obtain ⟨m,a,σ,common⟩ := s.threshold f
  have gp : 0 < 20*z₀ := mul_pos (by norm_num) s.zp
  obtain ⟨D,choose⟩ := TotalColoring.Flow.palette_power gp l lp
  have small : Graph.gain w ≤ 1/100 := by
    unfold Graph.gain
    linarith only [s.menu.small]
  refine ⟨m,a,σ,?_⟩
  filter_upwards [common,eventually_ge_atTop D] with d hd hd'
  obtain ⟨p,u,power,two,low,high⟩ := choose d hd'
  have dn := Nat.cast_nonneg (α := ℝ) d
  have cap : (p:ℝ) ≤ Graph.gain w/4*d := by
    linarith only [high,mul_le_mul_of_nonneg_right wide dn]
  have limit : (p:ℝ) ≤ d/100 := by
    linarith only [cap,mul_le_mul_of_nonneg_right small dn,dn]
  have count : 100*p ≤ d := by
    exact_mod_cast (show 100*(p:ℝ) ≤ d by linarith only [limit])
  let r := d+2-p
  have total : r+p = d+2 := by omega
  have sum : (r:ℝ)+p = d+2 := by exact_mod_cast total
  refine ⟨r,p,u,total,power,two,low,high,limit,?_,hd r ?_ (by omega) (by omega)⟩
  · linarith only [sum,low]
  · linarith only [sum,cap]

end MultiTotal.Residual

namespace MultiTotal.Residual

open TotalColoring.Selection TotalColoring.Flow TotalColoring.Oriented.System

structure PrintedWalkChoice (μ : ℕ) (w q ν κ δ z₀ τ τ₁ z L H A n k ε : ℝ) : Prop where
  mp : 0 < μ
  menu : TailBase w q ν
  cap : κ*(1/(10*(μ:ℝ))) ≤ 1
  dp : 0 < δ
  zp : 0 < z₀
  wide : 40*z₀ ≤ Graph.gain w/4
  stop : 0 < z
  top : z ≤ 1
  entry : τ₁ ≤ entryCap menu
  row : τ + 5*τ₁ ≤ 1/2
  room : 2*τ+(selectionError (Holder.duration w) ((w^2)^2) (Graph.gain w)+1)*τ₁ +
    lambdaBeta ((w^2)^2) (Graph.gain w)*δ ≤ (w^2)^2/6
  price : z = δ/(10*lambdaBeta ((w^2)^2) (Graph.gain w))
  lp : 0 < L
  target : Walk.Targets τ (2048*10^8/L) κ ν q (100*w)
  hp : 0 < H
  tail : Real.exp (-(H*z)) ≤ τ/4
  ap : 0 < A
  area : 1 ≤ n
  enough : 4/A ≤ n
  kp : 0 < k
  few : k*μ ≤ 0.004
  ep : 0 < ε
  base : 10*(H+1)*A ≤ τ₁
  stopCost : 10*(H+1)*k*(100*(μ:ℝ)/(20*z₀)) ≤ τ
  budget : A + 2*(100/(20*z₀/μ))^2*k + 200*(n/(1/(10*(μ:ℝ))))*ε/(20*z₀/μ) ≤ 1/L

private theorem printed_target_choice {w q ν τ κ : ℝ} (menu : TailBase w q ν)
    (tp : 0 < τ) (kp : 0 < κ) :
    ∃ L : ℝ, 0 < L ∧ Walk.Targets τ (2048*10^8/L) κ ν q (100*w) := by
  let t := min (1/100) (min (κ/100) (τ/200))
  have pos : 0 < t := by unfold t; positivity
  have lim : t ≤ 1/100 ∧ t ≤ κ/100 ∧ t ≤ τ/200 := by
    rw [← le_min_iff,← le_min_iff]
  let C : ℝ := 2048*10^8
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C/t,div_pos cp pos,?_⟩
  rw [show 2048*10^8/(C/t) = t by change C/(C/t) = t; field_simp]
  refine ⟨tp,pos.le,lim.1,by linarith only [lim.2.1],kp,by linarith only [lim.2.2],
    menu.ht,menu.few,menu.close,?_⟩
  linarith only [menu.mean,menu.wp,mul_le_mul_of_nonneg_left lim.1 menu.wp.le]

private theorem printed_walk_budget {μ : ℕ} {z₀ τ τ₁ L H : ℝ}
    (mp : 0 < μ) (zp : 0 < z₀) (tp : 0 < τ) (cp : 0 < τ₁)
    (lp : 0 < L) (hp : 0 < H) :
    ∃ A n k ε : ℝ, 0 < A ∧ 1 ≤ n ∧ 4/A ≤ n ∧ 0 < k ∧ k*μ ≤ 0.004 ∧ 0 < ε ∧
      10*(H+1)*A ≤ τ₁ ∧ 10*(H+1)*k*(100*(μ:ℝ)/(20*z₀)) ≤ τ ∧
      A + 2*(100/(20*z₀/μ))^2*k + 200*(n/(1/(10*(μ:ℝ))))*ε/(20*z₀/μ) ≤ 1/L := by
  let c := 1/L/3
  let X := 10*(H+1)
  have xc : 0 < X := by unfold X; positivity
  have pos : 0 < c := by unfold c; positivity
  let A := min c (τ₁/X)
  have ap : 0 < A := by unfold A; positivity
  let n := max 1 (4/A)
  have np : 0 < n := zero_lt_one.trans_le (le_max_left _ _)
  let Y := 2*(100/(20*z₀/μ))^2
  let Z := 100*(μ:ℝ)/(20*z₀)
  let W := 200*(n/(1/(10*(μ:ℝ))))/(20*z₀/μ)
  have yp : 0 < Y := by unfold Y; positivity
  have zp' : 0 < Z := by unfold Z; positivity
  have wp : 0 < W := by unfold W; positivity
  let k := min (0.004/(μ:ℝ)) (min (c/Y) (τ/(X*Z)))
  have kp : 0 < k := by unfold k; positivity
  have bounds : k ≤ 0.004/(μ:ℝ) ∧ k ≤ c/Y ∧ k ≤ τ/(X*Z) := by
    rw [← le_min_iff,← le_min_iff]
  refine ⟨A,n,k,c/W,ap,le_max_left _ _,le_max_right _ _,kp,
    (le_div_iff₀ (Nat.cast_pos.mpr mp)).mp bounds.1,div_pos pos wp,
    (le_div_iff₀' xc).mp (min_le_right _ _),?_,?_⟩
  · rw [mul_right_comm]
    exact (le_div_iff₀' (mul_pos xc zp')).mp bounds.2.2
  · have hh : A ≤ c := min_le_left _ _
    have hY : Y*k ≤ c := (le_div_iff₀' yp).mp bounds.2.1
    rw [mul_div_right_comm (200*(n/(1/(10*(μ:ℝ))))) (c/W)]
    change A + Y*k + W*(c/W) ≤ 1/L
    rw [mul_div_cancel₀ _ wp.ne']
    unfold c at hh hY ⊢
    linarith only [hh,hY]

theorem printed_walk_choices {μ : ℕ} {w q ν κ δ z₀ : ℝ} (mp : 0 < μ)
    (menu : TailBase w q ν) (kp : 0 < κ) (cap : κ*(1/(10*(μ:ℝ))) ≤ 1)
    (dp : 0 < δ) (limit : PrintedLimit w δ) (zp : 0 < z₀) (wide : 40*z₀ ≤ Graph.gain w/4) :
    ∃ τ τ₁ z L H A n k ε : ℝ, PrintedWalkChoice μ w q ν κ δ z₀ τ τ₁ z L H A n k ε := by
  obtain ⟨z,τ,τ₁,sp,top,tp,cp,entry,row,room,price⟩ :=
    printed_tolerances (Holder.duration w) menu.wp dp (entryCap_pos menu) limit
  obtain ⟨L,lp,target⟩ := printed_target_choice menu tp kp
  obtain ⟨H,hp,tail⟩ := stopping_time sp tp
  obtain ⟨A,n,k,ε,ap,area,enough,kpos,few,ep,base,stopCost,budget⟩ :=
    printed_walk_budget mp zp tp cp lp hp
  exact ⟨τ,τ₁,z,L,H,A,n,k,ε,mp,menu,cap,dp,zp,wide,sp,top,entry,row,room,
    price,lp,target,hp,tail,ap,area,enough,kpos,few,ep,base,stopCost,budget⟩

end MultiTotal.Residual

namespace MultiTotal.Residual

open Division.Frame

structure PrintedPrepared (N μ j : ℕ) (θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H : ℝ) : Prop where
  costs : PrintedCostBounds N μ j θ ξ η z₀ b n k (k*α/(1000*(μ:ℝ))) α ε κ δ τ τ₁ w q z ν L A H
  host : Parameters μ N j (α/8) (3*b) η θ z₀ α k
  many : 8 ≤ N
  area : 8 ≤ (N:ℝ)*(20*z₀)
  tp : 0 < θ
  tl : θ ≤ 1
  ep : 0 < η
  el : η ≤ 1
  wide : 40*z₀ ≤ Graph.gain w/4
  room : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b
  allowance : Entry.allowanceLimit μ η θ < 2*(3*b)/3
  drift : Transition.drift μ N η (20*z₀) ≤ (3*b)/6
  gap : 4*η ≤ b

variable {μ N j : ℕ} {w q ν κ δ z₀ τ τ₁ z L H A n k ε θ b η ξ α : ℝ}
    (h : PrintedWalkChoice μ w q ν κ δ z₀ τ τ₁ z L H A n k ε)

include h in
theorem PrintedWalkChoice.build (bags : 2*z₀ < 3/(32*(μ:ℝ)))
    (many : 8 ≤ N) (area : 8 ≤ (N:ℝ)*(20*z₀)) (large : n+1 ≤ N)
    (big : 1000*μ*(1+L)/(20*z₀)^2 ≤ N)
    (count : 4*μ ≤ j) (few : n/(1/(10*(μ:ℝ))) ≤ j)
    (tp : 0 < θ) (width : WidthBounds μ z₀ θ)
    (bp : 0 < b) (packing : PackingBounds μ j n k ε z₀ z κ b)
    (ep : 0 < η) (mass : MassBounds N μ j z₀ θ b η)
    (paired : ξ ≤ 0.0005) (ap : 0 < α) (al : α ≤ 1) :
    PrintedPrepared N μ j θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H := by
  let β := k*α/(1000*(μ:ℝ))
  have mp := h.mp
  have kp := h.kp
  have bp' : 0 < β := by unfold β; positivity
  have param : 1000*(μ:ℝ)*β = k*α :=
    mul_div_cancel₀ _ (by positivity : 1000*(μ:ℝ) ≠ 0)
  have kl : k ≤ 1 := by
    have one : 1 ≤ (μ:ℝ) := Nat.one_le_cast.mpr mp
    linarith only [mul_le_mul_of_nonneg_left one kp.le,h.few]
  have low : 1000*(μ:ℝ)*β ≤ k :=
    param.le.trans (mul_le_of_le_one_right kp.le al)
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) μ) bp'.le
  have small : Graph.gain w ≤ 1/100 := by
    unfold Graph.gain
    linarith only [h.menu.small]
  have stop : 20*z₀ ≤ 1/2 := by linarith only [small,h.wide]
  have pal : 20*z₀ ≤ Graph.gain w/4 := by linarith only [h.wide,h.zp]
  refine ⟨?_,?_,many,area,tp,width.tl,ep,mass.el,h.wide,mass.sqrt,mass.allowance,
    mass.drift,mass.gap⟩
  · exact ⟨mp,by omega,h.zp,stop,pal,bp,ep.le,width.grouped,paired,packing.rep,mass.gain,
      by linarith only [mass.gap,ep],zero_lt_one.trans_le h.area,kp.le,bp',ap,param,
      by linarith only [low,nn],by linarith only [low,nn,kl,large],
      by linarith only [low,nn,kl,h.area],packing.fourth,few,big,h.cap,packing.small,h.ep,
      packing.eb,packing.bound,packing.spare,h.lp,h.ap,h.enough,h.budget,h.dp,h.stop,h.top,
      h.hp,h.tail,h.base,h.stopCost,h.target,h.menu,h.entry,h.row,h.room,h.price⟩
  · exact ⟨mp,by omega,count,by positivity,by linarith only [al],by linarith only [ap],
      by positivity,ep.le,h.zp,by linarith only [stop],mass.room,width.cap,bags,mass.light,
      mass.tiny,h.few⟩

include h in
theorem PrintedWalkChoice.prepare (bags : 2*z₀ < 3/(32*(μ:ℝ))) :
    ∃ (N₀ j₀ : ℕ) (T : ℝ), 0 < T ∧ ∀ j : ℕ, j₀ ≤ j →
      ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ b : ℝ, 0 < b → b ≤ B →
          ∃ E : ℝ, 0 < E ∧ ∀ η : ℝ, 0 < η → η ≤ E →
            ∀ ξ : ℝ, ξ ≤ 0.0005 → ∀ α : ℝ, 0 < α → α ≤ 1 →
              PrintedPrepared N μ j θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H := by
  obtain ⟨u,hu⟩ := exists_nat_ge (n+1)
  obtain ⟨v,hv⟩ := exists_nat_ge (1000*μ*(1+L)/(20*z₀)^2)
  obtain ⟨r,hr⟩ := exists_nat_ge (8/(20*z₀))
  obtain ⟨i,hi⟩ := exists_nat_ge (n/(1/(10*(μ:ℝ))))
  obtain ⟨T,pt,width⟩ := width_interval h.mp h.zp
  refine ⟨max (max u v) (max 8 r),max (4*μ) i,T,pt,?_⟩
  intro j hj
  obtain ⟨B,pb,packing⟩ := packing_interval j n h.mp h.kp h.ep h.zp h.stop h.target.kp
  refine ⟨B,pb,?_⟩
  intro N hN θ tp tl b bp bl
  have pack := packing b bp bl
  obtain ⟨E,pe,mass⟩ := mass_interval (z₀ := z₀) (θ := θ) N bp pack.room pack.cost
  refine ⟨E,pe,?_⟩
  intro η ep el ξ paired α ap al
  have pos : 0 < 20*z₀ := mul_pos (by norm_num) h.zp
  exact h.build bags (by omega)
    ((div_le_iff₀ pos).mp (hr.trans (Nat.cast_le.mpr (by omega : r ≤ N))))
    (hu.trans (Nat.cast_le.mpr (by omega))) (hv.trans (Nat.cast_le.mpr (by omega)))
    (by omega) (hi.trans (Nat.cast_le.mpr (by omega))) tp (width θ tp tl) bp pack ep
    (mass η ep el) paired ap al

end MultiTotal.Residual

namespace MultiTotal.Residual

open Filter

variable {N μ j : ℕ} {θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H : ℝ}
    (h : PrintedPrepared N μ j θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H)

set_option maxHeartbeats 1300000 in
include h in
theorem PrintedPrepared.threshold (f u l : ℕ) (lp : 1 ≤ l) :
    ∃ (m a : ℕ) (σ : ℝ), ∀ᶠ d : ℕ in atTop,
      Inputs.Scale f u μ N j d (α/8) b η θ z₀ α ∧ TotalColoring.Host.Ready N d ∧
      100*μ ≤ d ∧ 1 ≤ Real.sqrt η*d ∧
      ∃ (r p i : ℕ), r+p = d+2 ∧ p = 2^(i+l) ∧ 2 ≤ p ∧
        20*z₀*d ≤ (p:ℝ) ∧ (p:ℝ) < 2*(20*z₀)*d ∧ (p:ℝ) ≤ d/100 ∧
        (r:ℝ) ≤ (1-20*z₀)*d+2 ∧
        Tests.PrintedCosts N d r μ f j m a θ ξ η (d*(Real.log d)^3) z₀ η b ((Real.log d)^4)
          n k (k*α/(1000*(μ:ℝ))) α ε κ δ τ τ₁ w q z ν σ (A/d)
          (((A*(k*α/(1000*(μ:ℝ))))^2/(16*n))/d) (τ/4) L A := by
  obtain ⟨m,a,σ,walk⟩ := h.costs.dyadic f l lp h.wide
  obtain ⟨D,large⟩ := Inputs.threshold f u h.host h.tp (by linarith only [h.costs.ztop])
    h.allowance h.drift h.many h.area h.ep h.costs.bp h.gap
  obtain ⟨R,ready⟩ := TotalColoring.Host.eventually_ready (Nat.one_le_cast.mpr h.costs.np)
  refine ⟨m,a,σ,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop R,eventually_ge_atTop (100*μ),
    linear_budget 1 (Real.sqrt_pos.mpr h.ep),walk] with d hd hr big root chosen
  exact ⟨large d hd,ready d hr,big,root,chosen⟩

end MultiTotal.Residual

namespace MultiTotal.Residual

open Filter Accounting Division Division.Frame Prepare Graph Graph.Selection Inputs TotalColoring.Host
open scoped Classical
noncomputable section

variable {N μ j n : ℕ} {θ ξ η z₀ b n₀ k β ε κ δ τ τ₁ w q z ν L₀ A H τ₀ c₀ : ℝ}
    (h : PrintedPrepared N μ j θ ξ η z₀ b n₀ k β ε κ δ τ τ₁ w q z ν L₀ A H)

set_option maxHeartbeats 3200000 in
include h in
theorem PrintedPrepared.late (l : ℕ) (lp : 1 ≤ l) (c : Cutoffs N n)
    (small : c₀ ≤ 1/(100*μ:ℝ)) (tiny : 2*c.θ ≤ 1/(100*μ:ℝ)) (hp : 0 < τ₀)
    (rate_bound : 3*rate N n ≤ η) (contacts : 3*rate N n ≤ 100*w)
    (hr : 100*w ≤ 1) (ha : c₀ ≤ 1/10000) (tc : c.θ ≤ θ)
    (init : c₀ ≤ ξ) (later : 2*c.θ ≤ ξ)
    (room : 2*θ ≤ 1/(10*(μ:ℝ))*(20*z₀)/100) :
    ∀ᶠ d : ℕ in atTop, ∃ r p i : ℕ, r+p = d+2 ∧ p = 2^(i+l) ∧ 2 ≤ p ∧
      20*z₀*d ≤ (p:ℝ) ∧ (p:ℝ) < 2*(20*z₀)*d ∧ (p:ℝ) ≤ d/100 ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
        [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj]
        {α : ℕ → ℝ} {m : ℕ} (X : G.Extraction d n N m α w c₀ β k) (L : X.later.Tests),
        X.later.FixedPartBounds c L c₀ (fixedScale μ) →
        G.delta = d → (∀ x, G.deg x = d) → G.OddCuts → G.mu ≤ μ →
        ∃ Z : X.Host L μ j (β/8) (3*b) θ η τ₀,
          Z.built.setup.ExactLabels ∧ Late Z.built.setup ((X.later.absorb L).exterior G d)
            ((X.later.absorb L).targets G d X.A) r p j z₀ b κ δ q w ν := by
  let f := ⌈400/τ₀⌉₊+8
  obtain ⟨m₁,a,σ,good⟩ := h.threshold f (exponent 1 j) l lp
  filter_upwards [good,virtual_cost f h.costs.zp] with d hd cost
  obtain ⟨scale,ready,big,large,r,p,i,pal,power,two,low,high,tinyP,target,s⟩ := hd
  refine ⟨r,p,i,pal,power,two,low,high,tinyP,?_⟩
  intro V E _ _ G _ _ _ α m X L parts degree reg odd mult
  obtain ⟨Z,labels,first⟩ := X.proposition_14_7_printed L c parts h.host h.many scale degree
    reg odd mult ready big small tiny hp target rate_bound contacts hr ha tc init later
    h.tp h.tl h.ep h.el large h.room s
  refine ⟨Z,labels,from_early Z.built.setup _ _ first Z.built.virtual Z.mult Z.pads
    reg (X.pad_bounds L c parts hr ha) (X.group_point L c parts tc) h.costs.mp
    X.positive two pal high.le cost ?_⟩
  linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left low (show 0 ≤ 1/(10*(μ:ℝ)) by positivity)]

end
end MultiTotal.Residual

namespace MultiTotal.Residual

open Filter Graph Graph.Selection
open scoped Classical
noncomputable section

variable {μ N j : ℕ} {c₀ lam ρ w q ν κ δ z₀ θ b η k n₀ ε τ τ₁ z L₀ A H : ℝ}

set_option maxHeartbeats 2200000 in
theorem printed_uniform (h : CutoffBounds μ q c₀ lam ρ w)
    (mp : 4 ≤ μ) (ts : θ ≤ ρ) (kp : 0 < k)
    (room : 2*θ ≤ 1/(10*(μ:ℝ))*(20*z₀)/100)
    (all : ∀ β : ℝ, 0 < β → β ≤ 1 →
      PrintedPrepared N μ j θ 0.0005 η z₀ b n₀ k β ε κ δ τ τ₁ w q z ν L₀ A H) :
    Uniform μ N j c₀ lam ρ w q ν κ δ z₀ θ b η k := by
  have one := all 1 zero_lt_one le_rfl
  unfold Uniform
  filter_upwards [h.prepare mp one.many one.tp ts one.ep kp] with n hn
  obtain ⟨c,rho,la,th,rate₁,rate₂,extract⟩ := hn
  refine ⟨c,rho,la,th,rate₁,rate₂,?_⟩
  intro α ap
  obtain ⟨m,ml,β,bp,bl,D₀,hD⟩ := extract α ap
  refine ⟨m,ml,β,bp,bl,?_⟩
  intro τ₀ hp l lp
  have param := all β bp (by linarith only [bl])
  obtain ⟨tiny,later⟩ := h.later (th.le.trans ts)
  filter_upwards [param.late l lp c h.degree tiny hp rate₁ rate₂ h.unit h.small th.le
    h.init later room,eventually_ge_atTop D₀] with d hd big
  obtain ⟨r,p,i,pal,power,two,low,high,tinyP,make⟩ := hd
  refine ⟨r,p,i,pal,power,two,low,high,tinyP,?_⟩
  intro V E _ _ G _ _ _ degree reg odd mult
  obtain ⟨X,res⟩ := hD G d big degree.le mult
  exact ⟨X,res,X.later.tests c,rfl,make X (X.later.tests c) res.2.1 degree reg odd mult⟩

end
end MultiTotal.Residual

namespace MultiTotal.Residual

open Filter Graph Graph.Selection TotalColoring.Flow
noncomputable section

variable {μ : ℕ} {c₀ lam ρ w q ν κ δ z₀ : ℝ}

theorem early_interval_printed (mp : 4 ≤ μ) (cut : CutoffBounds μ q c₀ lam ρ w)
    (menu : TailBase w q ν) (kp : 0 < κ) (cap : κ*(1/(10*(μ:ℝ))) ≤ 1) (dp : 0 < δ)
    (limit : PrintedLimit w δ) (zp : 0 < z₀) (wide : 40*z₀ ≤ Graph.gain w/4) (bags : 2*z₀ < 3/(32*(μ:ℝ))) :
    ∃ (N₀ j₀ : ℕ) (T k : ℝ), 0 < T ∧ 0 < k ∧ T ≤ ρ ∧
      2*T ≤ 1/(10*(μ:ℝ))*(20*z₀)/100 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ j : ℕ, j₀ ≤ j →
      ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ b : ℝ, 0 < b → b ≤ B → ∃ E : ℝ, 0 < E ∧
      ∀ η : ℝ, 0 < η → η ≤ E → Uniform μ N j c₀ lam ρ w q ν κ δ z₀ θ b η k := by
  have pos : 0 < μ := by omega
  obtain ⟨τ,τ₁,z,L,H,A,n,k,ε,h⟩ := printed_walk_choices pos menu kp cap dp limit zp wide
  obtain ⟨N₀,j₀,T,tp,prep⟩ := h.prepare bags
  have rp : 0 < ρ := lt_of_lt_of_le (mul_pos (by norm_num) cut.wp) cut.width
  let t := min T (min ρ (1/(10*(μ:ℝ))*(20*z₀)/100/2))
  have lim : t ≤ T ∧ t ≤ ρ ∧ t ≤ 1/(10*(μ:ℝ))*(20*z₀)/100/2 := by
    rw [← le_min_iff,← le_min_iff]
  refine ⟨N₀,j₀,t,k,by unfold t; positivity,h.kp,lim.2.1,by linarith only [lim.2.2],?_⟩
  intro θ hp ht j hj
  obtain ⟨B,bp,step⟩ := prep j hj
  refine ⟨B,bp,?_⟩
  intro N hn b posb bound
  obtain ⟨E,ep,finish⟩ := step N hn θ hp (ht.trans lim.1) b posb bound
  refine ⟨E,ep,?_⟩
  intro η pe he
  exact printed_uniform cut mp (ht.trans lim.2.1) h.kp (by linarith only [ht,lim.2.2])
    (finish η pe he 0.0005 le_rfl)

end
end MultiTotal.Residual

/-! Restore the printed multiplier at the call used for Theorem 1.6.
The palette construction follows MultiFixedTrade.PaletteEarly and
Parameters. Here δ can be smaller than the exceptional allowance.
The downstream bound only uses the sum of that allowance and 4δ. -/

namespace MultiTotal.FixedTrade

open Graph Residual TotalColoring.Flow

theorem palette_parameters_printed {μ : ℕ} (mp : 4 ≤ μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ a →
    ∃ u : ℝ, 0 < u ∧ ∀ lam : ℝ, 0 < lam → lam ≤ u →
    ∃ s : ℝ, 0 < s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
    ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ c : ℝ, 0 < c →
    ∃ (l : ℕ) (t : ℝ), 1 ≤ l ∧ 0 < t ∧ ∀ w : ℝ, 0 < w → w ≤ t →
      CutoffBounds μ (tailTheta w) c₀ lam ρ w ∧ TailBase w (tailTheta w) ν ∧
    ∃ z : ℝ, 0 < z ∧ z < c ∧ 20*z ≤ 1/2 ∧ 2*(20*z) < fixedScale μ/4 ∧
      Palette w (tailTheta w) ν z l ∧
    ∀ κ : ℝ, 0 < κ → κ*(1/(10*(μ:ℝ))) ≤ 1 → ∀ δ : ℝ, 0 < δ → PrintedLimit w δ →
    ∃ (N₀ j₀ : ℕ) (T k : ℝ), 0 < T ∧ 0 < k ∧ T ≤ ρ ∧
      2*T ≤ 1/(10*(μ:ℝ))*(20*z)/100 ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ j : ℕ, j₀ ≤ j →
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ b : ℝ, 0 < b → b ≤ B → ∃ E : ℝ, 0 < E ∧
    ∀ η : ℝ, 0 < η → η ≤ E →
      Residual.Uniform μ N j c₀ lam ρ w (tailTheta w) ν κ δ z θ b η k := by
  obtain ⟨a,ap,first⟩ := cutoff_intervals mp (show (0:ℝ) < 1 by norm_num)
  refine ⟨a,ap,?_⟩
  intro c₀ cp cl
  obtain ⟨u,up,second⟩ := first c₀ cp cl
  refine ⟨u,up,?_⟩
  intro lam lp ll
  obtain ⟨s,sp,third⟩ := second lam lp ll
  refine ⟨s,sp,?_⟩
  intro ρ rp rl ν vp vl c hc
  obtain ⟨a₁,ha,base⟩ := third ρ rp rl
  obtain ⟨a₂,hb,menu⟩ := tail_small vp vl
  obtain ⟨l,hl,a₃,hd,scale⟩ := FixedTrade.palette_small vp vl
  have pos := (fixedScale_bounds mp).1
  refine ⟨l,min a₁ (min a₂ (min a₃ (min c (fixedScale μ)))),hl,by positivity,?_⟩
  intro w wp bound
  simp only [le_min_iff] at bound
  obtain ⟨wa,wb,wd,wc,wt⟩ := bound
  have h := base w wp wa
  have m := menu w wp wb
  have cut : CutoffBounds μ (tailTheta w) c₀ lam ρ w :=
    ⟨m.ht,wp,h.scale,h.small,h.lam,h.order,h.width,m.tiny,m.beta,h.pairs,h.degree,h.init,h.unit⟩
  obtain ⟨z,zp,zl,rate,wide,bags,gl,small⟩ := FixedTrade.palette_reserve mp wp wc wt
  exact ⟨cut,m,z,zp,zl,gl,small,scale w wp wd z rate,
    fun _ kp cap _ dp lim => early_interval_printed mp cut m kp cap dp lim zp wide bags⟩

end MultiTotal.FixedTrade

namespace MultiTotal.FixedTrade

open Graph TotalColoring.Flow

set_option maxHeartbeats 1300000 in
theorem parameters_printed {μ : ℕ} (mp : 4 ≤ μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ a →
    ∃ u : ℝ, 0 < u ∧ ∀ lam : ℝ, 0 < lam → lam ≤ u →
    ∃ s : ℝ, 0 < s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
    ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ c : ℝ, 0 < c →
    ∃ t : ℝ, 0 < t ∧ ∀ w : ℝ, 0 < w → w ≤ t →
      Residual.CutoffBounds μ (tailTheta w) c₀ lam ρ w ∧
    ∃ z : ℝ, 0 < z ∧ z < c ∧ 20*z ≤ 1/2 ∧ 2*(20*z) < fixedScale μ/4 ∧
    ∃ (N₀ j₀ : ℕ) (T k κ δ : ℝ), 0 < T ∧ 0 < k ∧ T ≤ ρ ∧ T ≤ 20*z ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ T → ∀ j : ℕ, j₀ ≤ j →
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ b : ℝ, 0 < b → b ≤ B → ∃ E : ℝ, 0 < E ∧
    ∀ η : ℝ, 0 < η → η ≤ E →
      Uniform μ N j c₀ lam ρ w (tailTheta w) ν κ δ z θ (θ/(10^5*(μ:ℝ))) b η k := by
  obtain ⟨a,ap,start⟩ := palette_parameters_printed mp
  refine ⟨a,ap,?_⟩
  intro c₀ cp cl
  obtain ⟨u,up,next₁⟩ := start _ cp cl
  refine ⟨u,up,?_⟩
  intro lam lp ll
  obtain ⟨s,sp,next₂⟩ := next₁ _ lp ll
  refine ⟨s,sp,?_⟩
  intro ρ rp rl ν vp vl c hc
  obtain ⟨l,t,hl,ht,next₃⟩ := next₂ _ rp rl _ vp vl _ hc
  refine ⟨t,ht,?_⟩
  intro w wp wl
  obtain ⟨cut,_,z,zp,zl,gl,small,palette,start₀⟩ := next₃ _ wp wl
  let e := 20*z/100000
  have ep : 0 < e := by unfold e; positivity
  have bound : e*(1/(10*(μ:ℝ))) ≤ 1 := by
    have le := mul_le_mul_of_nonneg_left (fixedScale_bounds mp).2.1 ep.le
    change e * fixedScale μ ≤ 1
    unfold e at *
    linarith only [gl,le]
  obtain ⟨δ,dp,de,limit⟩ := Residual.printed_limit wp ep
  obtain ⟨N₀,j₀,T,k,tp,kp,tl,base,choose⟩ := start₀ _ ep bound _ dp limit
  refine ⟨cut,z,zp,zl,gl,small,max N₀ 3,j₀,min T (20*z),k,e,δ,by positivity,kp,
    (min_le_left _ _).trans tl,min_le_right _ _,?_⟩
  intro θ hp le j hj
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp le
  have room : 2*θ ≤ fixedScale μ*(20*z)/100 := by
    unfold fixedScale
    linarith only [base,h₁]
  obtain ⟨B,hB,step⟩ := choose _ hp h₁ _ hj
  have pos : 0 < μ := by omega
  let θ₂ := θ/(10^5*(μ:ℝ))
  have tpos : 0 < θ₂ := by unfold θ₂; positivity
  refine ⟨min B (θ₂*(20*z)/((μ:ℝ)+1)),by positivity,?_⟩
  intro N hn b bp hb
  obtain ⟨hn₀,np⟩ := max_le_iff.mp hn
  obtain ⟨b₁,b₂⟩ := le_min_iff.mp hb
  obtain ⟨E,hE,last⟩ := step _ hn₀ _ bp b₁
  let boundη := min E (min 1 (min ((20*z)^4/10^12) (min (b/4)
    (min ((b*(20*z)/10000)^2) ((b*θ/(10^5*(μ:ℝ)))^2)))))
  refine ⟨boundη,by unfold boundη; positivity,?_⟩
  intro η positive low
  simp only [boundη,le_min_iff] at low
  obtain ⟨e₁,el,tiny,ratio,pay,root⟩ := low
  have cap : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b := by
    have le := Real.sqrt_le_iff.mpr ⟨by positivity,root⟩
    rw [div_le_iff₀ hp]
    exact (le_div_iff₀' (by positivity)).mp le
  have fee : e+4*δ ≤ 20*z/10000 := by
    unfold e at de ⊢
    linarith only [zp,de]
  exact uniform (last _ positive e₁) cut palette hl mp np zp gl small hp
    (by linarith only [h₂,gl]) room rfl positive tiny (by linarith only [ratio])
    pay ((le_div_iff₀' (by positivity)).mp b₂) fee el cap

end MultiTotal.FixedTrade
