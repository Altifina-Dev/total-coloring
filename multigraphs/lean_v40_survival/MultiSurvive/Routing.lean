import MultiSurvive.Track
import MultiReserve.Power
import MultiCut.Certificate
import MultiCut.Routed
import MultiPath.Shared
import MultiCut.Returns
import MultiPath.Families
import MultiPath.Scale
import MultiPath.Estimates
import MultiPath.Misses

/-! Take the routed families from the same initial split. -/

/-! A single split and recoloring with the return estimate and
all the ordinary path distributions. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def TrackedRouted (pieces : I → Prop) (j r h : ℕ) (θ η t ε L : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    Tracks G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    EarlyRoutes G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L

end
end MultiTotal.Stage

/-! The return estimate is for the same assignments that determined
the matching family. No new choice of a reserve is made here. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

set_option maxHeartbeats 2000000 in
theorem routed_with_split {q α n t₀ ε : ℝ} (qp : 0 < q) (ap : 0 < α) (al : α ≤ 1/2)
    (host : ∀ x, (H).deg x = d) (hd : OriginalDensity G P d N q α) (size : 1.9 * n ≤ N)
    (bound : ErrorBound d j t (4*share j) n (q*α/100))
    (tiny : 2.5 * (q*α/100) ≤ 0.9 * n) (small : 1000 * η ≤ 1) (tp : 0 < t₀)
    (enough : 4 / t₀ ≤ n) (lp : 0 < L) (ep : 0 < ε)
    (budget : t₀ + 2 * (100 / (4*share j)) ^ 2 * q + 600 * n * ε / (4*share j) ≤ 1 / L)
    (chosen : TrackedForCounts G P Q pieces j r (routingTime (4*share j) n t₀ q α) θ η t ε L) :
    TrackedRouted G P Q pieces j r (routingTime (4*share j) n t₀ q α) θ η t ε L := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,go⟩ := chosen
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,?_⟩
  have cut := c.certificate qp ap al host rfl hd size bound
  have p := c.final
  unfold Prepared at p
  have ret := p.returns_restored small (fun x _ => c.same x) cut tiny lp tp ep.le enough budget
  exact ⟨ret,go ret⟩

end
end MultiTotal.Stage

/-! One recoloring, the two path families, and the same host
for the original count estimates. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def TrackedPaths (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    Tracks G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    4 * η ≤ 0.49 * z ∧
    Both G P Q A B S Y (G.liftNames P Q F) R' r h m k (4*share j) η L z (cap/d) τ

set_option maxHeartbeats 2600000 in
theorem path_families_with_split {q α n t₀ ε σ z a v cap τ : ℝ} {m : ℕ} (qp : 0 < q) (ap : 0 < α) (al : α ≤ 1/2)
    (host : ∀ x, (H).deg x = d) (hd : OriginalDensity G P d N q α) (size : 1.9 * n ≤ N)
    (bound : ErrorBound d j t (4*share j) n (q*α/100))
    (tiny : 2.5 * (q*α/100) ≤ 0.9 * n) (small : 1000 * η ≤ 1) (tp : 0 < t₀)
    (enough : 4 / t₀ ≤ n) (lp : 0 < L) (ep : 0 < ε)
    (budget : t₀ + 2 * (100 / (4*share j)) ^ 2 * q + 600 * n * ε / (4*share j) ≤ 1 / L)
    (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (room : 9 * (4 * η * d / ε) + allowance d ≤ d)
    (area : 10 * (1+L) * (20 + 30/(4*share j)) / (4*share j) ≤ N)
    (loss : ∀ u : ℝ, |u - (4*share j) / 4 * d| ≤ 3 →
      SmallLoss d (routingTime (4*share j) n t₀ q α) (4*share j) L t ((Real.log d)^2)
        (2*10^8*(d:ℝ)^((1:ℝ)/3)) (2*(Real.log d)^2) u)
    (sc : ∀ u : ℝ, (4*share j)*d/5 ≤ u →
      StopScale d m (4*share j) η u t ((Real.log d)^2) (2*10^8*(d:ℝ)^((1:ℝ)/3))
        (2*(Real.log d)^2) σ z n q (q*α/100) (a/d) (v/d) (cap/d) τ (τ/4))
    (chosen : TrackedForCounts G P Q pieces j r (routingTime (4*share j) n t₀ q α) θ η t ε L) :
    TrackedPaths G P Q pieces j r (routingTime (4*share j) n t₀ q α) m θ η t ε L z cap τ := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,_⟩ :=
    routed_with_split G P Q qp ap al host hd size bound tiny small tp enough lp ep budget chosen
  have stop := sc k c.setting.scale.lower
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,stop.core,?_⟩
  exact c.both qp ap al host rfl hd size bound half big ep room lp
    (by unfold routingTime duration; omega) area (loss k c.setting.scale.close) stop ret

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def TrackedPathHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ : ℝ) : Prop :=
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.TrackedPaths G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ

end
end MultiTotal.Graph.Extraction

/-! A common recoloring with ordinary transfer distributions
and a weighted stopped path system. The time horizons are chosen
before the degree threshold. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve Walk
open scoped Classical
noncomputable section

set_option maxHeartbeats 4200000 in
theorem path_host_with_split {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (area : 8 ≤ (N:ℝ)*(4*share j)) (upper : 4*share j ≤ 1/4)
    (thin : 4*θ+13*c.θ < 1/(N:ℝ))
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ))
    (ε : ℝ) (ep : 0 < ε) (room : 72*(3*rate N n) ≤ ε) (sm : 1000*(3*rate N n) ≤ 1)
    (L b t₀ : ℝ) (lp : 0 < L) (np : 0 < b) (tp : 0 < t₀) (qp : 0 < γ)
    (window : 1.9 * b ≤ N) (enough : 4 / t₀ ≤ b)
    (fit : ∀ x : ℝ, 0 < x → x ≤ 1/2 → 2.5 * (γ*x/100) ≤ 0.9 * b)
    (budget : t₀ + 2 * (100 / (4*share j)) ^ 2 * γ + 600 * b * ε / (4*share j) ≤ 1 / L)
    (size : 10 * (1+L) * (20 + 30/(4*share j)) / (4*share j) ≤ N)
    (z τ cap ξ H : ℝ) (zp : 0 < z) (zl : z ≤ 1) (tau : 0 < τ)
    (cp : 0 < cap) (xp : 0 < ξ) (xs : 2 ≤ ξ * b)
    (base : 10 * H * ξ ≤ cap) (mass : 10 * H * γ * (100 / (4*share j)) ≤ τ)
    (occ : 40 * b * (3*rate N n) < γ / 4) (core : 4 * (3*rate N n) ≤ 0.49 * z)
    (tail : ∀ s : ℝ, 0 < s → ∃ (σ : ℝ) (m : ℕ),
      0 < σ ∧ σ ≤ 1 ∧ σ ≤ s ∧ σ * m ≤ H ∧ 2 * σ + (1 - σ * z) ^ (m+2) ≤ τ / 2) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ M D₀ : ℕ, ∀ D ≥ D₀, ∃ m l : ℕ,
      4*share j*D ≤ ((2^m:ℕ):ℝ) ∧ (∀ i : ℕ, 4*share j*D ≤ ((2^i:ℕ):ℝ) → m ≤ i) ∧
      ((2^m:ℕ):ℝ) < 2*(4*share j)*D ∧ l+2^m=D+2 ∧ l ≤ D ∧ D ≤ 2*l ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj],
        (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.TrackedPathHost c j l (Stage.routingTime (4*share j) b t₀ γ β) M θ (3*rate N n) ε L z cap τ := by
  have pn : 0 < N := by omega
  have et : 0 < 3*rate N n := by unfold rate; positivity
  obtain ⟨J,jmin,β,bp,bs,go⟩ :=
    reserve_host_with_split hn hN α pos c r a γ lam₀ θ gp rp scale small lam width cost hl tiny beta
      j p hj hp ht ts up area (by linarith only [upper]) thin reserve ε ep
        (by linarith only [et,room])
  let h := Stage.routingTime (4*share j) b t₀ γ β
  obtain ⟨A,host⟩ := go L h
  obtain ⟨B,power⟩ := Stage.power_choice_with_split j upper ep et room
  have wp : 0 < share j := by unfold share; positivity
  have bp' : 0 < γ*β/100 := by positivity
  obtain ⟨C,err⟩ := Filter.eventually_atTop.1
    (Stage.cut_error_scale np bp' wp ht (by positivity : 0 < 4*share j))
  obtain ⟨σ,v,M,stop⟩ := stop_scale (by positivity : 0 < 4*share j) ht np qp bp'
    xp cp tau zp zl sm (fit β bp bs) occ core xs base mass tail
  obtain ⟨E₀,st⟩ := Filter.eventually_atTop.1 stop
  obtain ⟨E₁,large⟩ := TotalColoring.Restore.scale_powers 2 le_rfl
  obtain ⟨E₂,big⟩ := exists_nat_gt (2 / (3*rate N n))
  refine ⟨J,jmin,β,bp,bs,M,max (max A (max B C)) (max E₀ (max E₁ E₂)),?_⟩
  intro D hd
  obtain ⟨⟨da,db,dc⟩,d₀,d₁,d₂⟩ :=
    (show (A ≤ D ∧ B ≤ D ∧ C ≤ D) ∧ E₀ ≤ D ∧ E₁ ≤ D ∧ E₂ ≤ D by omega)
  have two : 2 ≤ 3*rate N n * D := (div_le_iff₀' et).mp (big.le.trans (Nat.cast_le.mpr d₂))
  have sz : 9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ D := by
    obtain ⟨_,_,_,_,limit,_⟩ := large D d₁
    have mass : 4 * (3*rate N n) * D / ε ≤ (D:ℝ) / 18 := by
      rw [div_le_iff₀ ep]
      linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) D)]
    change 9 * _ + (D:ℝ)^((4:ℝ)/5) ≤ _
    linarith only [limit, mass]
  obtain ⟨m,l,lo,least,hi,split,rd,half,choose⟩ := power D db
  refine ⟨m,l,lo,least,hi,split,rd,half,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,concl,⟨Q,pads,regQ,muQ,gap,law,chosen⟩,loss⟩ := host G D da reg mu
  have counts := choose G _ (h := h) Q chosen lp (by unfold h Stage.routingTime duration; omega) size loss
  refine ⟨X,concl,Q,pads,regQ,muQ,gap,law,?_⟩
  exact Stage.path_families_with_split G _ Q qp bp bs regQ (X.whole_density (X.later.tests c))
    window (err D dc) (fit β bp bs) sm tp enough lp ep budget half two sz size loss (st D d₀) counts

end
end MultiTotal.Graph

/-! Theorem 5.4(1), with the ordinary transfer distributions
on the same recoloring. The number of allowed reserve jumps is
one more than the length parameter m of the stopped system. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {G P Q} {m : ℕ} {ε z cap τ : ℝ}

set_option maxHeartbeats 2400000 in
theorem TrackedPaths.theorem_5_4_one (hpath : TrackedPaths G P Q pieces j r h m θ η t ε L z cap τ) :
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    Tracks G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      PathInputs (H₀) U₁ (narrow (H) (X) R') A B S k η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
      PathEstimates (H₀) U₁ (narrow (H) (X) R')
        (narrow (H) (X) (G.liftNames P Q F)) A B S k z (4*share j) d D := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,small,U,D,ok,inputs,spec⟩ := hpath
  obtain ⟨away,hm,dis⟩ := ok.avoid
  have p := c.final
  unfold Prepared at p
  exact ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec.estimates p small hm dis away⟩

end
end MultiTotal.Stage
