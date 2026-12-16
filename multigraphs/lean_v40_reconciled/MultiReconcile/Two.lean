import MultiReconcile.Shore
import MultiAssemble.Theorem

/-!
Theorem 1.3 via the sharper reserve bound in Section 11.

This is the witness-preserving version of MultiSurvive.Track through
MultiSurvive.Theorem. The reserve selected before the exceptional sets
now carries ShoreSplit through every choice. After Joint.lemma_11_1_ten
has used the upper bound we forget it and return the original ColoredHost.
The last steps reuse the proofs in MultiInc, MultiSlot, MultiType and
MultiAssemble on that output, with their original numerical hypotheses.
-/

/-! Carry the reserve estimates through the common choices of Theorems 5.2 and 5.3. -/

/-! Supply the exceptional classes to the guarantee of Theorem 5.3.
One prior reserve works before choosing the numbers of colors. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def RefinedChosen (pieces : I → Prop) (j : ℕ) (θ η t ε : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R : Finset (H).EdgeType) (k : ℕ),
    |(k:ℝ) - (4 * share j) / 4 * d| ≤ 3 ∧
    ∀ r s : ℕ, 4*share j*d ≤ s → r + s = d + 2 → r ≤ d → d ≤ 2*r →
      ∃ (F : Finset E) (R' : Finset (H).EdgeType),
        ShoreSplit G P Q pieces j θ R ∧
        Common G P Q A B S R R' F θ η (4*share j) t ε j k r

set_option maxHeartbeats 1500000 in
theorem choose_reserve_with_shores {p : ℕ} {β ε : ℝ} [NeZero d]
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    {lab : G.PadVertex P N d → (H).EdgeType → PadClasses.Label (θ*(4*share j))}
    (prior : ShoreBefore pads lab pieces j p β t θ η)
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ η) (reg : ∀ x, G.deg x = d)
    (nonempty : ∀ i, P.opposite i ≠ i → (P.part i).Nonempty)
    (gm : G.mu ≤ 2) (hm : (H).mu ≤ 2)
    (tp : 0 < t) (tl : t ≤ 1) (ep : 0 < ε) (room : 4 * η * d / ε ≤ d)
    (sc : ∀ u : ℝ, |u - (4*share j) / 4 * d| ≤ 3 →
      BoundaryScale d N (4*share j) η u ∧ 1 ≤ (Real.log d)^2 ∧
        ((N:ℝ)+2)*t*(4*share j) ≤ (Real.log d)^2) :
    RefinedChosen G P Q pieces j θ η t ε := by
  obtain ⟨K',inst,A,B,S,zones,ss,sides⟩ := active_zones G P N d
  obtain ⟨base,divide,choose⟩ := prior
  have split := base.original false
  let R := base.reserve false
  let k := base.k
  have close : |(k:ℝ) - (4*share j) / 4 * d| ≤ 3 := by
    change |(base.k:ℝ) - _| ≤ _
    exact abs_le.mpr ⟨by linarith only [split.degrees.low],
      by linarith only [split.degrees.high]⟩
  obtain ⟨scale,ll,slack⟩ := sc k close
  have ready : ReserveSetting G P Q A B S θ η (4*share j) t k :=
    ⟨reg,bounds,geom,nonempty,pads,gm,hm,zones,ss,sides,scale,tp,tl,ll,slack⟩
  have sp : SplitAtPairs G P Q R (4*share j) := by
    intro i _ x hx
    rw [show 4*share j/4 = share j by ring]
    exact ((divide false).track.2 i x hx).1
  have initial := ready.initial sp split.regR
  let m := coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)
  let Y := classes G P N d (liftClass (put (X)) (assign S m ε))
  obtain ⟨size,few,short⟩ := eligible G P Q (A := A) (B := B) (S := S)
    (R := R) (u := (k:ℝ)) (D := originalDegree G P N d) (γ := 4*share j)
    (t := t) (l := (Real.log d)^2) initial ss sides pads ep room p
  refine ⟨K',inst,A,B,S,R,k,close,?_⟩
  intro r s hs eq hr half
  obtain ⟨F,R',first,early⟩ := choose Y size few short r s hs eq hr half
  exact ⟨F,R',divide false,ready,initial,ready.final sp first,first,early⟩

end
end MultiTotal.Stage

/-! The two reserves on the common extraction from Theorems 5.1–5.3.
The time in the flow estimate can be chosen after the density gap.
All thresholds are independent of the order of the graph. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve Walk
open scoped Classical
noncomputable section

namespace Extraction

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def RefinedReserveHost (c : Cutoffs N n) (j : ℕ) (θ η ε : ℝ) : Prop :=
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RefinedChosen G P B (X.smallPart c) j c.θ η θ ε

end Extraction

set_option maxHeartbeats 1600000 in
theorem reserve_host_with_shores {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (area : 8 ≤ (N:ℝ)*(4*share j)) (upper : 4*share j ≤ 1)
    (thin : 4*θ+13*c.θ < 1/(N:ℝ))
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ))
    (ε : ℝ) (ep : 0 < ε) (room : 4*(3*rate N n) ≤ ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∀ (L : ℝ) (h : ℕ), ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.RefinedReserveHost c j θ (3*rate N n) ε ∧
          ∀ u : ℝ, |u - (4*share j) / 4 * D| ≤ 3 →
            SmallLoss D h (4*share j) L θ ((Real.log D)^2)
              (2*10^8*(D:ℝ)^((1:ℝ)/3)) (2*(Real.log D)^2) u := by
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    shore_host hn hN α pos c r a γ lam₀ θ gp rp scale small lam width cost hl tiny beta
      j p hj hp ht ts up area upper thin reserve
  refine ⟨J,jmin,β,bp,bs,?_⟩
  intro L h
  have g : 0 < 4*share j := by unfold share; positivity
  have np : 0 < N := by omega
  have et : 0 < 3*rate N n := by unfold rate; positivity
  have sm : 13*(3*rate N n) ≤ 1 := by linarith only [cost,scale,small]
  obtain ⟨B,sc⟩ := Walk.reserve_scale g upper (Nat.cast_nonneg N) et sm ht L h
  refine ⟨max 4 (max A B),?_⟩
  intro V E _ _ G _ D hd reg mu
  obtain ⟨four,large⟩ := max_le_iff.mp hd
  obtain ⟨da,db⟩ := max_le_iff.mp large
  obtain ⟨X,concl,good⟩ := extract G D da reg mu
  obtain ⟨bounds,geom,ne⟩ := X.selected_bounds c concl reg mu four width small
  obtain ⟨Q,pads,host,hm,gap,law,_,_,prior⟩ := good
  let _ : NeZero D := ⟨X.positive.ne'⟩
  refine ⟨X,concl,⟨Q,pads,host,hm,gap,law,?_⟩,fun u hu => (sc D db u hu).2.2.2⟩
  refine Stage.choose_reserve_with_shores G _ Q pads prior bounds geom reg ne mu hm ht ts ep ?_ ?_
  · rw [div_le_iff₀ ep]
    exact (mul_le_mul_of_nonneg_right room (Nat.cast_nonneg D)).trans_eq (mul_comm _ _)
  · intro u hu
    obtain ⟨a,b,c,_⟩ := sc D db u hu
    exact ⟨a,b,c⟩

end
end MultiTotal.Graph

/-! Specialize the universal pair of color counts to the least
admissible power of two. This also supplies the room in the class
estimate for the weight test. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def RefinedForCounts (pieces : I → Prop) (j r h : ℕ) (θ η t ε L : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    (Returns S T Y h d L →
      EarlyRoutes G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L)

set_option maxHeartbeats 1200000 in
theorem power_choice_with_shores (j : ℕ) (gl : 4*share j ≤ 1/4) {η ε : ℝ}
    (ep : 0 < ε) (et : 0 < η) (room : 72 * η ≤ ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ m r : ℕ,
      4*share j*d ≤ ((2^m:ℕ):ℝ) ∧ (∀ b : ℕ, 4*share j*d ≤ ((2^b:ℕ):ℝ) → m ≤ b) ∧
      ((2^m:ℕ):ℝ) < 2*(4*share j)*d ∧ r+2^m=d+2 ∧ r ≤ d ∧ d ≤ 2*r ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E) (P : Parts I V)
        {N h : ℕ} (Q : G.PadGraphs P N d) {pieces : I → Prop} {θ t L : ℝ},
        RefinedChosen G P Q pieces j θ η t ε → 0 < L → 0 < h →
        10 * (1+L) * (20 + 30/(4*share j)) / (4*share j) ≤ N →
        (∀ u : ℝ, |u - (4*share j) / 4 * d| ≤ 3 →
          SmallLoss d h (4*share j) L t ((Real.log d)^2)
            (2*10^8*(d:ℝ)^((1:ℝ)/3)) (2*(Real.log d)^2) u) →
        RefinedForCounts G P Q pieces j r h θ η t ε L := by
  obtain ⟨A,pow⟩ := late_power (by unfold share; positivity) gl
  obtain ⟨B,large⟩ := TotalColoring.Restore.scale_powers 2 le_rfl
  obtain ⟨C,big⟩ := exists_nat_gt (2 / η)
  refine ⟨max A (max B C),?_⟩
  intro d hd
  obtain ⟨a,rest⟩ := max_le_iff.mp hd
  obtain ⟨b,c⟩ := max_le_iff.mp rest
  obtain ⟨m,r,lo,least,hi,split,rd,half⟩ := pow d a
  refine ⟨m,r,lo,least,hi,split,rd,half,?_⟩
  intro V E I _ _ _ G P N h Q pieces θ t L chosen lp hp size loss
  obtain ⟨K,inst,U,W,S,R,k,close,select⟩ := chosen
  obtain ⟨F,R',tracked,data⟩ := select r (2^m) lo split rd half
  refine ⟨K,inst,U,W,S,R,R',F,k,tracked,data,?_⟩
  have two : 2 ≤ η * d := (div_le_iff₀' et).mp (big.le.trans (Nat.cast_le.mpr c))
  have small : 9 * (4 * η * d / ε) + allowance d ≤ d := by
    obtain ⟨_,_,_,_,limit,_⟩ := large d b
    have mass : 4 * η * d / ε ≤ (d:ℝ) / 18 := by
      rw [div_le_iff₀ ep]
      linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) d)]
    change 9 * _ + (d:ℝ)^((4:ℝ)/5) ≤ _
    linarith only [limit, mass]
  exact data.routes half two ep small lp hp size (loss k close)

end
end MultiTotal.Stage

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

def RefinedRouted (pieces : I → Prop) (j r h : ℕ) (θ η t ε L : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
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
theorem routed_with_shores {q α n t₀ ε : ℝ} (qp : 0 < q) (ap : 0 < α) (al : α ≤ 1/2)
    (host : ∀ x, (H).deg x = d) (hd : OriginalDensity G P d N q α) (size : 1.9 * n ≤ N)
    (bound : ErrorBound d j t (4*share j) n (q*α/100))
    (tiny : 2.5 * (q*α/100) ≤ 0.9 * n) (small : 1000 * η ≤ 1) (tp : 0 < t₀)
    (enough : 4 / t₀ ≤ n) (lp : 0 < L) (ep : 0 < ε)
    (budget : t₀ + 2 * (100 / (4*share j)) ^ 2 * q + 600 * n * ε / (4*share j) ≤ 1 / L)
    (chosen : RefinedForCounts G P Q pieces j r (routingTime (4*share j) n t₀ q α) θ η t ε L) :
    RefinedRouted G P Q pieces j r (routingTime (4*share j) n t₀ q α) θ η t ε L := by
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

def RefinedPaths (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    4 * η ≤ 0.49 * z ∧
    Both G P Q A B S Y (G.liftNames P Q F) R' r h m k (4*share j) η L z (cap/d) τ

set_option maxHeartbeats 2600000 in
theorem path_families_with_shores {q α n t₀ ε σ z a v cap τ : ℝ} {m : ℕ} (qp : 0 < q) (ap : 0 < α) (al : α ≤ 1/2)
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
    (chosen : RefinedForCounts G P Q pieces j r (routingTime (4*share j) n t₀ q α) θ η t ε L) :
    RefinedPaths G P Q pieces j r (routingTime (4*share j) n t₀ q α) m θ η t ε L z cap τ := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,_⟩ :=
    routed_with_shores G P Q qp ap al host hd size bound tiny small tp enough lp ep budget chosen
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

def RefinedPathHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ : ℝ) : Prop :=
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RefinedPaths G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ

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
theorem path_host_with_shores {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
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
          X.RefinedPathHost c j l (Stage.routingTime (4*share j) b t₀ γ β) M θ (3*rate N n) ε L z cap τ := by
  have pn : 0 < N := by omega
  have et : 0 < 3*rate N n := by unfold rate; positivity
  obtain ⟨J,jmin,β,bp,bs,go⟩ :=
    reserve_host_with_shores hn hN α pos c r a γ lam₀ θ gp rp scale small lam width cost hl tiny beta
      j p hj hp ht ts up area (by linarith only [upper]) thin reserve ε ep
        (by linarith only [et,room])
  let h := Stage.routingTime (4*share j) b t₀ γ β
  obtain ⟨A,host⟩ := go L h
  obtain ⟨B,power⟩ := Stage.power_choice_with_shores j upper ep et room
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
  exact Stage.path_families_with_shores G _ Q qp bp bs regQ (X.whole_density (X.later.tests c))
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
theorem RefinedPaths.theorem_5_4_one (hpath : RefinedPaths G P Q pieces j r h m θ η t ε L z cap τ) :
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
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

/-! Theorem 5.4 with the original split data. -/

/-! All three numbered conclusions of Theorem 5.4 on one and the
same system of paths. The matching switches use actual edge names. -/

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

variable [DecidableRel G.underlying.Adj]

def RefinedPathTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      PathInputs (H₀) U₁ (narrow (H) (X) R') A B S k η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
      PathEstimates (H₀) U₁ (narrow (H) (X) R')
        (narrow (H) (X) (G.liftNames P Q F)) A B S k z (4*share j) d D ∧
      ∃ s : D.Screen,
        s.near = First.Contacts.near G.underlying d scale O W (original G P N d) ∧
        Walk.Transfers (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (First.Contacts.light G.underlying d scale O W (original G P N d))
          (flowLength (4*share j) L h) s

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 4200000 in
theorem RefinedPaths.transfers (p : RefinedPaths G P Q pieces j r h m θ η t ε L z cap τ)
    (contacts : First.Contacts G.underlying d σ O W) (away : ∀ x ∈ O, P.exterior x)
    (host : ∀ x, (H).deg x = d) (np : 0 < N)
    (row : τ+5*cap ≤ 1/2) (ht : 0 < scale) (pos : 0 ≤ σ) (tiny : 100*σ ≤ scale^3/100)
    (ready : Affordable d r (flowLength (4*share j) L h) N (4*share j) ε τ
      (2048*10^8/L) κ ν scale (100*σ))
    (bounds : ∀ u : ℝ, (4*share j)*d/5 ≤ u →
      12*η*d + 2*(Real.log d)^2 ≤ ε*u/2 ∧
      9 * (4 * η * d / ε) + allowance d ≤ κ*d/10) :
    RefinedPathTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec⟩ := p.theorem_5_4_one
  have incl (x : V) (hx : x ∈ O) : original G P N d x ∈ S :=
    original_exterior G P N d c.setting.live_eq x (away x hx)
  let s := contacts.screen (original G P N d) D incl ready.1 row ht pos tiny
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,rfl,?_⟩
  obtain ⟨room,group⟩ := bounds k c.setting.scale.lower
  obtain ⟨inc,size,starts⟩ := ok.visits c.setting.live_eq host c.setting.pads np
  obtain ⟨nn,mass,rows,small⟩ :=
    contacts.light_bounds (original G P N d) S (by have := ready.1; omega) ht
  obtain ⟨m',a,q,cost⟩ := ready.2 k c.setting.scale.lower
    (Walk.misses (H₀) (fun i => narrow (H) (X) (U i)) S) S (visitFamily G P Q)
    (First.Contacts.light G.underlying d scale O W (original G P N d))
    ⟨inc,size,starts,nn,mass,rows,small⟩
  exact c.transfers room group ok inputs s cost

end
end MultiTotal.Stage

/-! The transfer conclusions on the padded host of Theorem 5.1. -/

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def RefinedTransferHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RefinedPathTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ)
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem RefinedPathHost.transfers (ph : X.RefinedPathHost c j r h m t η ε L z cap τ)
    (rate : 3 * Selection.rate N n ≤ 100 * σ) (np : 0 < N)
    (row : τ+5*cap ≤ 1/2) (ht : 0 < weightThreshold σ) (pos : 0 ≤ σ)
    (tiny : 100*σ ≤ (weightThreshold σ)^3/100)
    (ready : Walk.Affordable D r (Walk.flowLength (4*TotalColoring.Reserve.share j) L h)
      N (4*TotalColoring.Reserve.share j) ε τ (2048*10^8/L) κ ν (weightThreshold σ) (100*σ))
    (bounds : ∀ u : ℝ, (4*TotalColoring.Reserve.share j)*D/5 ≤ u →
      12*η*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
      9 * (4 * η * D / ε) + Stage.allowance D ≤ κ*D/10) :
    X.RefinedTransferHost c j r h m t η ε L z cap τ κ ν := by
  obtain ⟨contacts,away⟩ := X.exterior_contacts c rate
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.transfers contacts away host np row ht pos tiny ready bounds⟩

end
end MultiTotal.Graph.Extraction

/-! The path incidence and test bounds hold for the same recoloring
and the same system as the average in Theorem 5.4(3). -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

def RefinedLocalTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      PathInputs (H₀) U₁ (narrow (H) (X) R') A B S k η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
      PathEstimates (H₀) U₁ (narrow (H) (X) R')
        (narrow (H) (X) (G.liftNames P Q F)) A B S k z (4*share j) d D ∧
      ∃ s : D.Screen,
        s.near = First.Contacts.near G.underlying d scale O W (original G P N d) ∧
        Walk.Transfers (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (First.Contacts.light G.underlying d scale O W (original G P N d))
          (flowLength (4*share j) L h) s ∧
        let sites := roots G.underlying (original G P N d) (visitFamily G P Q) s.near
          (First.Contacts.light G.underlying d scale O W (original G P N d))
        let paths := positivePath D
        Incidence sites (rootBound N d) ∧ Incidence paths (pathBound m N d) ∧
        ∀ n : ℕ, Incidence (checks sites paths r n)
          (checkBound r n (rootBound N d) (pathBound m N d)) ∧
          Incidence (Holder.join (checks sites paths r n) (flip (checks sites paths r n)))
            (checkBound r n (rootBound N d) (pathBound m N d) ^ 2)

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 3200000 in
theorem RefinedPathTransfers.local_tests (p : RefinedPathTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale O W)
    (contacts : First.Contacts G.underlying d σ O W) (host : ∀ x, (H).deg x = d)
    (np : 0 < N) (rd : r ≤ d) (targets : G.PadBounds P N d → ∀ s ∈ W, s.card ≤ (N+2)*d) :
    RefinedLocalTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers⟩ := p
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,?_⟩
  have sym (x y) (hy : x ∈ s.near y) : y ∈ s.near x := by
    rw [eq] at hy ⊢
    exact First.Contacts.near_symm _ _ _ _ _ _ hy
  have bd (x) : (s.near x).card ≤ d := by
    by_cases hx : x ∈ S
    · exact s.bound x hx
    have e : s.near x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hx (s.sub y (sym y x hy))
    rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨load,size,_⟩ := ok.visits c.setting.live_eq host c.setting.pads np
  have size' : ∀ Z ∈ visitFamily G P Q, Z.card ≤ 4002*N*d := by
    intro Z hZ
    exact_mod_cast size Z hZ
  have hroot := roots_incidence (θ := scale) (original G P N d) (visitFamily G P Q)
    contacts bd sym load size' (targets c.setting.bounds)
  have pdata := c.final
  unfold Prepared at pdata
  have hpath := path_incidence D (spec.row_support pdata) (by rwa [Fintype.card_fin])
  exact ⟨hroot,hpath,fun n => ⟨incidence_checks hroot hpath r n,overlap_checks hroot hpath r n⟩⟩

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def RefinedLocalHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RefinedLocalTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ)
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem RefinedTransferHost.local_tests (ph : X.RefinedTransferHost c j r h m t η ε L z cap τ κ ν)
    (rate : 3 * Selection.rate N n ≤ 100 * σ) (np : 0 < N) (rd : r ≤ D) :
    X.RefinedLocalHost c j r h m t η ε L z cap τ κ ν := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.local_tests (X.exterior_contacts c rate).1
    host np rd (X.target_size c)⟩

end
end MultiTotal.Graph.Extraction

/-! Theorem 5.4 with the threshold, gain and reserve fraction fixed
before the transfer allowances. This form permits further upper bounds
on the tolerances in the next step. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem theorem_5_4_with_shores (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ τ cap κ : ℝ, 0 < δ → δ ≤ 1 → 0 < τ → 0 < cap → 0 < κ → τ+5*cap ≤ 1/2 →
      ∀ L : ℝ, 1 ≤ L → 2048*10^8/L ≤ 1/100 → 100*(2048*10^8/L) ≤ κ →
        200*(2048*10^8/L) ≤ τ → 64*(2048*10^8/L) ≤ ν →
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3 ≤ N ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                X.RefinedLocalHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L δ cap τ κ ν := by
  obtain ⟨z,zp,width₀,hl,cube,sq,baseV,tinyV⟩ :=
    transfer_seed (min ρ c₀) ν (by positivity) vp
      ((min_le_left _ _).trans (by linarith only [tiny,narrow]))
  obtain ⟨width,control⟩ := le_min_iff.mp width₀
  have gp : 0 < gain z := by unfold gain; positivity
  have gl : gain z ≤ 1 := by
    have le : z ≤ 1 := by linarith only [width,narrow,tiny]
    have zz := pow_le_pow_left₀ zp.le le 2
    unfold gain
    linarith only [zz]
  obtain ⟨j,hj,low,high⟩ := Stage.dyadic_fraction (gain z) gp gl
  have zle : z^2 ≤ 1 := by
    have bound := pow_le_pow_left₀ zp.le (show z ≤ 1 by linarith only [width,narrow,tiny]) 2
    simpa only [one_pow] using bound
  refine ⟨z,j,zp,by linarith only [control,zp],width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ τ cap κ dp dl tau capP kp row L lp tl ts av light
  have lp' : 0 < L := by linarith only [lp]
  have targets : Walk.Targets τ (2048*10^8/L) κ ν (weightThreshold z) (100*z) := by
    refine ⟨tau,by positivity,tl,ts,kp,av,hl,baseV,tinyV,?_⟩
    have le : 100*z ≤ 1 := by linarith only [width,narrow,tiny]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) le)
      (by norm_num)).trans light
  have g : 0 < 4*share j := by linarith only [gp,low]
  obtain ⟨A,hA⟩ := exists_nat_gt (8/(4*share j))
  have upper : 4*share j ≤ 1/4 := by linarith only [high,gl]
  obtain ⟨H,posH,tail⟩ := Walk.stop_tail dp dl tau
  obtain ⟨γ₀,b,t₀,ε,ξ,gp₀,bp,tp,ep,xp,enough,fit,bd,xs,base,mass⟩ :=
    Walk.stop_window _ L H τ cap g (by linarith only [upper]) lp posH tau capP
  obtain ⟨B,hB⟩ := exists_nat_gt (1.9*b)
  obtain ⟨C,hC⟩ := exists_nat_gt (10 * (1+L) * (20 + 30/(4*share j)) / (4*share j))
  refine ⟨γ₀,b,t₀,ε,max (max 3 A) (max B C),
    gp₀,bp,tp,ep,?_⟩
  intro N hN
  obtain ⟨⟨hn,ha⟩,hb,hc⟩ := (show (3 ≤ N ∧ A ≤ N) ∧ B ≤ N ∧ C ≤ N by omega)
  have area := (div_lt_iff₀ g).mp (hA.trans_le (Nat.cast_le.mpr ha))
  have window := hB.le.trans (Nat.cast_le.mpr hb)
  have size := hC.le.trans (Nat.cast_le.mpr hc)
  intro θ₁ cp cs cr
  obtain ⟨n₀,cut⟩ := paper_cutoffs z a ρ θ₁ (4*share j) γ₀ N zp tiny width narrow
    hn g gp₀ cp cs cr
  obtain ⟨n₁,small⟩ := route_threshold N
    (by positivity : 0 < min ε (min (γ₀ / (4*b)) δ))
  obtain ⟨n₂,ex⟩ := Stage.single_threshold N g ep kp
  refine ⟨max (max n₀ n₁) n₂,?_⟩
  intro n hn''
  obtain ⟨hn',hn₂⟩ := max_le_iff.mp hn''
  obtain ⟨one,two⟩ := ex n hn₂
  obtain ⟨K',extra⟩ := Filter.eventually_atTop.1 (Stage.single_scale g ep kp one two)
  obtain ⟨c,lam,rho,theta,pn,ng,cost,pp,ps,thin,budget⟩ := cut n (max_le_iff.mp hn').1
  obtain ⟨room₀,sm⟩ := small n (max_le_iff.mp hn').2
  obtain ⟨room,hb₀,hd₀⟩ := (show 72*(3*rate N n) ≤ ε ∧
      72*(3*rate N n) ≤ γ₀/(4*b) ∧ 72*(3*rate N n) ≤ δ by
    simpa only [le_min_iff] using room₀)
  have occ : 40 * b * (3*rate N n) < γ₀ / 4 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*b)).mp hb₀,gp₀]
  have core : 4 * (3*rate N n) ≤ 0.49 * δ := by linarith only [hd₀,dp]
  refine ⟨c,lam,rho,theta,cost,hn,?_⟩
  intro α pos
  obtain ⟨J,jmin,β,bpos,bs,M,K,go⟩ :=
    path_host_with_shores pn hn α pos c z a γ₀ (weightThreshold z) (protectionRate N)
      ng zp (by linarith only [narrow,width,zp]) tiny lam.le (by rw [rho]; exact width)
      cost hl cube sq j p hj hp pp ps (by rw [theta]; exact cp) area.le
      upper thin budget ε ep room sm L b t₀ (by linarith only [lp]) bp tp gp₀ window enough fit bd size
      δ τ cap ξ H dp dl tau capP xp xs base mass occ core tail
  have hp' : 0 < Stage.routingTime (4*share j) b t₀ γ₀ β := by
    unfold Stage.routingTime Walk.duration
    omega
  obtain ⟨K₂,ready⟩ := targets.affordable g ep
    (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
    (Walk.flowLength_pos g lp' hp')
  obtain ⟨K₃,big⟩ := exists_nat_ge (4/z^2)
  refine ⟨J,jmin,β,bpos,bs,M,max (max (max K K') K₂) K₃,?_⟩
  intro D hd'
  obtain ⟨pre,hk₃⟩ := max_le_iff.mp hd'
  refine ⟨(div_le_iff₀' (by positivity : 0 < z^2)).mp (big.trans (Nat.cast_le.mpr hk₃)),?_⟩
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp pre
  obtain ⟨hd,hk⟩ := max_le_iff.mp hk₁
  obtain ⟨k,r,fit,least,lt,split,rd,half,host⟩ := go D hd
  refine ⟨k,r,fit,least,lt,split,?_,rd,half,extra D hk,?_⟩
  · have eq : (r:ℝ) + ((2^k:ℕ):ℝ) = D + 2 := by exact_mod_cast split
    linarith only [lt,eq,mul_le_mul_of_nonneg_right high.le (Nat.cast_nonneg (α := ℝ) D)]
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  have th := ph.transfers cost (by omega) row hl zp.le cube (ready D hk₂ r rd half) (extra D hk)
  exact ⟨X,hc,th.local_tests cost (by omega) rd⟩

end
end MultiTotal.Graph

/-! Retain the split when selecting the trials. -/

/-! Both schedules and Theorem 5.4 use the same
host, palette, recoloring, transfers, screen and indexed paths. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

def RefinedRoundTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale σ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      PathInputs (H₀) U₁ (narrow (H) (X) R') A B S k η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
      PathEstimates (H₀) U₁ (narrow (H) (X) R')
        (narrow (H) (X) (G.liftNames P Q F)) A B S k z (4*share j) d D ∧
      ∃ s : D.Screen,
        s.near = First.Contacts.near G.underlying d scale O W (original G P N d) ∧
        Walk.Transfers (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (First.Contacts.light G.underlying d scale O W (original G P N d))
          (flowLength (4*share j) L h) s ∧
        Holder.PaperBounds D G.underlying (original G P N d) O W σ scale ν ∧
        Holder.TrialBounds D G.underlying (original G P N d) O W σ scale ν ∧
        let sites := roots G.underlying (original G P N d) (visitFamily G P Q) s.near
          (First.Contacts.light G.underlying d scale O W (original G P N d))
        let paths := positivePath D
        Incidence sites (rootBound N d) ∧ Incidence paths (pathBound m N d) ∧
        ∀ n : ℕ, Incidence (checks sites paths r n)
          (checkBound r n (rootBound N d) (pathBound m N d)) ∧
          Incidence (Holder.join (checks sites paths r n) (flip (checks sites paths r n)))
            (checkBound r n (rootBound N d) (pathBound m N d) ^ 2)

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 3200000 in
theorem RefinedLocalTransfers.rounds (p : RefinedLocalTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale O W)
    (contacts : First.Contacts G.underlying d σ O W) (away : ∀ x ∈ O, P.exterior x)
    (price : Holder.PaperPrices d σ scale ν cap)
    (pal : (1-Graph.gain σ/4)*d ≤ r) (rd : r ≤ d) (htau : 0 ≤ τ) (row : τ+5*cap ≤ 1/2) :
    RefinedRoundTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,tests⟩ := p
  let link := c.multilink ok spec contacts away price.size price.base.ht price.base.wp.le
    price.base.tiny price.base.beta price.base.small row
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,
    price.trials link pal rd ?_,price.toPrices.trials link pal rd ?_,tests⟩
  · intro T steps last
    exact c.vacancy ok spec link T steps htau last
  · intro T steps last
    exact c.vacancy ok spec link T steps htau last

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def RefinedRoundHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RefinedRoundTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ) σ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem RefinedLocalHost.rounds (ph : X.RefinedLocalHost c j r h m t η ε L z cap τ κ ν)
    (rate : 3 * Selection.rate N n ≤ 100 * σ)
    (price : Holder.PaperPrices D σ (weightThreshold σ) ν cap)
    (pal : (1-gain σ/4)*D ≤ r) (rd : r ≤ D) (htau : 0 ≤ τ) (row : τ+5*cap ≤ 1/2) :
    X.RefinedRoundHost c j r h m t η ε L z cap τ κ ν := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  obtain ⟨contacts,away⟩ := X.exterior_contacts c rate
  exact ⟨B,pads,host,mult,gap,law,path.rounds contacts away price pal rd htau row⟩

end
end MultiTotal.Graph.Extraction

/-! Claim 10.2 and Claim 10.3 starting from a regular multigraph of
multiplicity at most two, including the minimum round count. The upper bound on the entry constant is
chosen before the walk length and before the input degree. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem exact_trials_with_shores (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ δ τ cap κ : ℝ, 0 < δ → δ ≤ 1 → 0 < τ → 0 < cap → cap ≤ b₀ → 0 < κ → τ+5*cap ≤ 1/2 →
      ∀ L : ℝ, 1 ≤ L → 2048*10^8/L ≤ 1/100 → 100*(2048*10^8/L) ≤ κ →
        200*(2048*10^8/L) ≤ τ → 64*(2048*10^8/L) ≤ ν →
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3 ≤ N ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                X.RefinedRoundHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L δ cap τ κ ν := by
  obtain ⟨c₁,cp,base⟩ := TotalColoring.Flow.tail_small vp vl
  obtain ⟨z,j,zp,smallZ,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,go₁⟩ :=
    theorem_5_4_with_shores p hp a ρ ν (min c₀ c₁) (by positivity) tiny rp narrow vp
  obtain ⟨small₀,small₁⟩ := le_min_iff.mp smallZ
  obtain ⟨b₀,bp,capPrice⟩ := Holder.paper_prices (base z zp small₁)
  refine ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,b₀,bp,?_⟩
  intro δ τ cap κ dp dl tau capP caple kp row L lp tl ts av light
  obtain ⟨D₁,prices⟩ := capPrice cap capP caple
  obtain ⟨γ₀,b,t₀,ε,N₀,gp,bp',tp,ep,go⟩ :=
    go₁ δ τ cap κ dp dl tau capP kp row L lp tl ts av light
  refine ⟨γ₀,b,t₀,ε,N₀,gp,bp',tp,ep,?_⟩
  intro N hN θ₁ pos smallθ tight
  obtain ⟨n₀,f⟩ := go N hN θ₁ pos smallθ tight
  refine ⟨n₀,?_⟩
  intro n hn
  obtain ⟨c,lam,rho,theta,cost,np,g⟩ := f n hn
  refine ⟨c,lam,rho,theta,cost,np,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  refine ⟨J,jmin,β,bpos,bs,M,max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,ph.rounds cost (prices D d₁) pal rd tau.le row⟩

end
end MultiTotal.Graph

/-! A simultaneous selection for the original exterior, all original
parts and all paired cores of a single padded host. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

def RefinedSelectedTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale σ δ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      PathInputs (H₀) U₁ (narrow (H) (X) R') A B S k η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
      PathEstimates (H₀) U₁ (narrow (H) (X) R')
        (narrow (H) (X) (G.liftNames P Q F)) A B S k z (4*share j) d D ∧
      ∃ s : D.Screen,
        s.near = First.Contacts.near G.underlying d scale O W (original G P N d) ∧
        Walk.Transfers (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (First.Contacts.light G.underlying d scale O W (original G P N d))
          (flowLength (4*share j) L h) s ∧
        Walk.Picked (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (flowLength (4*share j) L h) s G.underlying O W (original G P N d)
          (testPart G P N d) scale δ ((σ^2)^2) ∧
        Holder.PaperBounds D G.underlying (original G P N d) O W σ scale ν ∧
        Holder.TrialBounds D G.underlying (original G P N d) O W σ scale ν ∧
        let sites := roots G.underlying (original G P N d) (visitFamily G P Q) s.near
          (First.Contacts.light G.underlying d scale O W (original G P N d))
        let paths := positivePath D
        Incidence sites (rootBound N d) ∧ Incidence paths (pathBound m N d) ∧
        ∀ n : ℕ, Incidence (checks sites paths r n)
          (checkBound r n (rootBound N d) (pathBound m N d)) ∧
          Incidence (Holder.join (checks sites paths r n) (flip (checks sites paths r n)))
            (checkBound r n (rootBound N d) (pathBound m N d) ^ 2)

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ δ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 4400000 in
theorem RefinedRoundTransfers.choose (q : RefinedRoundTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ O W)
    (host : ∀ v, (H).deg v = d) (np : 1 ≤ N) (rd : r ≤ d)
    (small : 4*η ≤ 0.49*z) (mean : 2*(100*σ) ≤ ν/4)
    (price : Walk.Price N d m (Holder.duration σ) (4*share j) scale z ν δ τ cap
      ((σ^2)^2) (Graph.gain σ)) :
    RefinedSelectedTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ δ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,paper,trials,tests⟩ := q
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,?_,paper,trials,tests⟩
  obtain ⟨link,T,table,ep,gp,steps,last,_,tail,_⟩ := trials
  have p := c.final
  unfold Prepared at p
  rw [← ep]
  refine spec.select p small (testPart G P N d) link T ?_ np (by rwa [Fintype.card_fin])
    (testPart_size G P Q host c.setting.pads np) (testPart_disjoint G P)
    (c.absent_bound ok spec) steps (by rwa [Fintype.card_fin]) mean tail inputs
    (avoid_tests G P Q c.setting.sides) eq transfers
  rw [ep,gp]
  exact price

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def RefinedSelectedHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RefinedSelectedTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ) σ δ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 3700000 in
theorem RefinedRoundHost.choose (ph : X.RefinedRoundHost c j r h m t η ε L z cap τ κ ν)
    (np : 1 ≤ N) (rd : r ≤ D) (small : 4*η ≤ 0.49*z) (mean : 2*(100*σ) ≤ ν/4)
    (price : Walk.Price N D m (Holder.duration σ) (4*TotalColoring.Reserve.share j)
      (weightThreshold σ) z ν δ τ cap ((σ^2)^2) (gain σ)) :
    X.RefinedSelectedHost c j r h m t η ε L z cap τ κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.choose host np rd small mean price⟩

end
end MultiTotal.Graph.Extraction

/-! Theorem 5.5 and the residual graph with their initial split. -/

/-! The interchanges on the same host as the joint path and transfer estimates. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

def RefinedPaintedTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale σ δ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    ShoreSplit G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      PathInputs (H₀) U₁ (narrow (H) (X) R') A B S k η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
      PathEstimates (H₀) U₁ (narrow (H) (X) R')
        (narrow (H) (X) (G.liftNames P Q F)) A B S k z (4*share j) d D ∧
      ∃ s : D.Screen,
        s.near = First.Contacts.near G.underlying d scale O W (original G P N d) ∧
        Walk.Transfers (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (First.Contacts.light G.underlying d scale O W (original G P N d))
          (flowLength (4*share j) L h) s ∧
        Walk.Recolored (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
          U₁ S A B Y k (2048*10^8/(L*d)) (10^8) κ ν (visitFamily G P Q)
          (flowLength (4*share j) L h) s G.underlying O W (original G P N d)
          (testPart G P N d) scale δ ((σ^2)^2) ∧
        Holder.PaperBounds D G.underlying (original G P N d) O W σ scale ν ∧
        Holder.TrialBounds D G.underlying (original G P N d) O W σ scale ν ∧
        let sites := roots G.underlying (original G P N d) (visitFamily G P Q) s.near
          (First.Contacts.light G.underlying d scale O W (original G P N d))
        let paths := positivePath D
        Incidence sites (rootBound N d) ∧ Incidence paths (pathBound m N d) ∧
        ∀ n : ℕ, Incidence (checks sites paths r n)
          (checkBound r n (rootBound N d) (pathBound m N d)) ∧
          Incidence (Holder.join (checks sites paths r n) (flip (checks sites paths r n)))
            (checkBound r n (rootBound N d) (pathBound m N d) ^ 2)

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ δ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 4400000 in
theorem RefinedSelectedTransfers.recolor
    (q : RefinedSelectedTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ δ O W) :
    RefinedPaintedTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ δ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,picked,paper,trials,tests⟩ := q
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,?_,paper,trials,tests⟩
  obtain ⟨link,_⟩ := trials
  have p := c.final
  unfold Prepared at p
  exact picked.recolor spec p.zones link.incl
    (link.contacts.light_bounds (original G P N d) S (by have := link.big; omega) link.ht).1

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def RefinedPaintedHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RefinedPaintedTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ) σ δ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 3700000 in
theorem RefinedSelectedHost.recolor (ph : X.RefinedSelectedHost c j r h m t η ε L z cap τ κ ν δ) :
    X.RefinedPaintedHost c j r h m t η ε L z cap τ κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.recolor⟩

end
end MultiTotal.Graph.Extraction

/-! Theorem 5.5 from a regular multigraph of
multiplicity at most two. The total discrepancy tolerance and the
transfer tolerance can be chosen after the dyadic reserve fraction. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem theorem_5_5_with_shores (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ κ : ℝ, 0 < δ → 0 < κ →
      ∃ z' τ cap L : ℝ, 0 < z' ∧ z' ≤ 1 ∧ 0 < τ ∧ 0 < cap ∧ 1 ≤ L ∧
      TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z)*z' ≤ δ/20 ∧
      (TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z))^2*(3*z') ≤ ((z^2)^2)/400 ∧
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3 ≤ N ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                X.RefinedPaintedHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L z' cap τ κ ν δ := by
  obtain ⟨z,j,zp,smallZ,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,b₀,bp,go₁⟩ :=
    exact_trials_with_shores p hp a ρ ν (min c₀ (ν/800)) (by positivity) tiny rp narrow vp vl
  obtain ⟨small₀,small₁⟩ := le_min_iff.mp smallZ
  have mean : 2*(100*z) ≤ ν/4 := by linarith only [small₁]
  have gainP : 0 < gain z := by unfold gain; positivity
  have res : 0 < 4*share j := by linarith only [low,gainP]
  refine ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp
  obtain ⟨z',τ,cap,posZ,leZ,tau,capP,caple,row,room,budget,costZ⟩ :=
    Walk.tolerances (Holder.duration z) ((z^2)^2) (gain z) δ b₀ (by positivity) gainP dp bp
  obtain ⟨L,lp,tl,ts,av,light⟩ := large_return τ κ ν tau kp vp
  obtain ⟨γ₀,b,t₀,ε,N₀,gp,bp',tp,ep,go⟩ :=
    go₁ z' τ cap κ posZ leZ tau capP caple kp row L lp tl ts av light
  refine ⟨z',τ,cap,L,posZ,leZ,tau,capP,lp,budget,costZ,γ₀,b,t₀,ε,N₀,gp,bp',tp,ep,?_⟩
  intro N hN θ₁ pos smallθ tight
  obtain ⟨n₀,f⟩ := go N hN θ₁ pos smallθ tight
  obtain ⟨n₁,small'⟩ := route_threshold N posZ
  refine ⟨max n₀ n₁,?_⟩
  intro n hn
  obtain ⟨c,lam,rho,theta,cost,np,g⟩ := f n (max_le_iff.mp hn).1
  have core : 4*(3*rate N n) ≤ 0.49*z' := by
    linarith only [(small' n (max_le_iff.mp hn).2).1,posZ]
  refine ⟨c,lam,rho,theta,cost,np,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  obtain ⟨D₁,prices⟩ := Walk.price_threshold M ν (by omega : 1 ≤ N) res hl
    (by positivity : 0 < (z^2)^2) dp tau.le posZ leZ room budget costZ
  refine ⟨J,jmin,β,bpos,bs,M,max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,(ph.choose (by omega) rd core mean (prices D d₁)).recolor⟩

end
end MultiTotal.Graph

/-! All bounds on the remaining graph come from the same
named early coloring, with the original protected names and reserve. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

open TotalColoring.Oriented

def RefinedLateInput (pieces : I → Prop) (p j r h m : ℕ) (θ η t ε L κ ν scale σ δ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    ShoreSplit G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (T Z : Fin r → Finset (↥((H).inside (X)))) (paths : System.Trial (↥(X)) (Fin r) m → Prop)
      (paint : ↥(X) → Option (Fin r)),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      Walk.Painted (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
        U₁ T Z S A B k G.underlying O W (original G P N d) (testPart G P N d)
        d scale δ ((σ^2)^2) ν paths paint ∧
      Walk.SiteCounts (H₀) U₁ Z (testPart G P N d) m d ∧
      Remaining G P Q A B S R F Z paint p η κ δ

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ δ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

variable {p : ℕ}

set_option maxHeartbeats 6200000 in
theorem RefinedPaintedTransfers.late
    (q : RefinedPaintedTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale σ δ O W)
    (host : ∀ v, (H).deg v = d)
    (sc : LateScale d N m (4*share j) η t)
    (pal : 3*(d:ℝ)/4 ≤ r) (split : p+r = d+2) (room : (p:ℝ) ≤ 2*(4*share j)*d) :
    RefinedLateInput G P Q pieces p j r h m θ η t ε L κ ν scale σ δ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,tracked,c,ret,U,D,ok,inputs,spec,s,eq,transfers,out,paper,trials,tests⟩ := q
  obtain ⟨tab,x,T,law,pos,safe,swaps,sets,sites,dis,ind,prior,avg,
    M,paths,usedEq,ins,pack,counts,terminal,Z,paint,done,misses⟩ := out
  have changes := done.site_counts swaps sets sites (testPart_watched G P Q)
  refine ⟨K',inst,A,B,S,R,R',F,k,tracked,c,U,T,Z,paths,paint,ok,done,changes,?_⟩
  have cost := ok.reserves c sc changes done.matchings done.separate
  refine ⟨(ok.contact_bounds c.setting.bounds changes done.matchings).early sc c.setting.geom pal,
    swaps.after done.individual done.total (ok.before c.setting),done.protected_uncolored,?_,
    ?_,cost.1,cost.2⟩
  · intro v hv
    simpa only [Fintype.card_fin] using done.live_degree_sum v hv (c.setting.live_degree host v hv)
  · intro i hi x hx
    exact ok.pair_degree c c.paired_split host rfl changes done.matchings done.separate
      sc.pair split room hi hx

end
end MultiTotal.Stage

/-! A single graph-level entry point to the uncolored graph estimates.
The final degree bound is increased after the walk length is fixed. -/

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def RefinedLateHost (c : Cutoffs N n) (p j r h m : ℕ) (t η ε L κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.RefinedLateInput G P B (X.smallPart c) p j r h m c.θ η t ε L κ ν (weightThreshold σ) σ δ
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {p j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 3700000 in
theorem RefinedPaintedHost.late (ph : X.RefinedPaintedHost c j r h m t η ε L z cap τ κ ν δ)
    (sc : Stage.LateScale D N m (4*TotalColoring.Reserve.share j) η t)
    (pal : 3*(D:ℝ)/4 ≤ r) (split : p+r=D+2) (room : (p:ℝ) ≤ 2*(4*TotalColoring.Reserve.share j)*D) :
    X.RefinedLateHost c p j r h m t η ε L κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.late host sc pal split room⟩

end
end MultiTotal.Graph.Extraction

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem after_early_with_shores (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ κ : ℝ, 0 < δ → 0 < κ →
      ∃ z' τ cap L : ℝ, 0 < z' ∧ z' ≤ 1 ∧ 0 < τ ∧ 0 < cap ∧ 1 ≤ L ∧
      TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z)*z' ≤ δ/20 ∧
      (TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z))^2*(3*z') ≤ ((z^2)^2)/400 ∧
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3 ≤ N ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                X.RefinedLateHost c (2^k) j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L κ ν δ := by
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    theorem_5_5_with_shores p hp a ρ ν c₀ small tiny rp narrow vp vl
  have gp : 0 < gain z := by unfold gain; positivity
  have gl : gain z ≤ 1 := by unfold gain; linarith only [zle]
  have res : 0 < 4*share j := by linarith only [low,gp]
  refine ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp
  obtain ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,go⟩ :=
    step₁ δ κ dp kp
  refine ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,?_⟩
  intro N hN θ₁ pos smallθ tight
  obtain ⟨n₀,f⟩ := go N hN θ₁ pos smallθ tight
  refine ⟨max n₀ 1,?_⟩
  intro n hn
  obtain ⟨c,lam,rho,theta,cost,np,g⟩ := f n (max_le_iff.mp hn).1
  refine ⟨c,lam,rho,theta,cost,np,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  have nn : 0 < n := (max_le_iff.mp hn).2
  have np' : 0 < N := by omega
  have ep : 0 < 3*rate N n := by unfold rate; positivity
  have tp : 0 < protectionRate N := by unfold protectionRate; positivity
  obtain ⟨D₁,price⟩ := Stage.late_scale N M res ep tp
  refine ⟨J,jmin,β,bpos,bs,M,max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,?_⟩
  have lowr : 3*(D:ℝ)/4 ≤ r := by
    linarith only [pal,mul_le_mul_of_nonneg_right gl (Nat.cast_nonneg D)]
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,ph.late (price D d₁) lowr ((Nat.add_comm _ _).trans split) lt.le⟩

end
end MultiTotal.Graph

/-! The colored replacement is on the uncolored graph of the
very same matchings that carry all the estimates for 5.5. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

open TotalColoring.Oriented

variable {G P Q} {p m : ℕ} {ε κ ν scale σ δ β : ℝ} {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 2400000 in
theorem RefinedLateInput.complete
    (input : RefinedLateInput G P Q pieces p j r h m θ η t ε L κ ν scale σ δ O W)
    (host : ∀ v, (H).deg v = d) (geo : G.SmallBounds P pieces d θ η)
    (gap : (H).HostGap d N β) (large : Large p d N m j θ η t β)
    (psum : p+r = d+2) (tiny : 400*θ < 4*share j) (cost : κ + 4*δ ≤ (4*share j)/10000) :
    Completed G P Q pieces p j r h m θ η t ε L κ ν scale σ δ β O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,ok,done,changes,rem⟩ := input
  refine ⟨K',inst,A,B,S,R,R',F,k,track.track,c,U,T,Z,paths,paint,ok,done,changes,rem,?_⟩
  have budget := large.budget k c.setting.scale.lower c.first.high
  exact ok.lemma_11_1_ten c rem host large.scale changes done.matchings done.separate psum
    track geo gap budget tiny large.six large.tail cost

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

variable {X} {c : Cutoffs N n} {p j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

open TotalColoring.Reserve

set_option maxHeartbeats 2300000 in
theorem RefinedLateHost.complete
    (input : X.RefinedLateHost c p j r h m t (3*rate N n) ε L κ ν δ)
    (concl : X.Conclusions c (weightThreshold σ)) (reg : ∀ v, G.deg v = D)
    (large : Stage.Large p D N m j c.θ (3*rate N n) t β)
    (psum : p+r = D+2) (tiny : 400*c.θ < 4*share j) (cost : κ + 4*δ ≤ (4*share j)/10000) :
    X.ColoredHost c p j r h m t (3*rate N n) ε L κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,late⟩ := input
  exact ⟨B,pads,host,mult,gap,law,
    late.complete host (X.small_bounds c concl reg) gap large psum tiny cost⟩

end
end MultiTotal.Graph.Extraction

/-! Lemma 11.1 following Theorems 5.1–5.5. The constants for
the signed estimate are chosen before the extraction. The degree
threshold can then absorb all reserve and rounding errors. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem lemma_11_1_reconciled (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ κ : ℝ, 0 < δ → 0 < κ → κ + 4*δ ≤ (4*share j)/10000 →
      ∃ z' τ cap L : ℝ, 0 < z' ∧ z' ≤ 1 ∧ 0 < τ ∧ 0 < cap ∧ 1 ≤ L ∧
      TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z)*z' ≤ δ/20 ∧
      (TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z))^2*(3*z') ≤ ((z^2)^2)/400 ∧
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        400*θ₁ < 4*share j →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3*rate N n ≤ (4*share j)^4/10^12 ∧ 3 ≤ N ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                X.ColoredHost c (2^k) j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
                  (protectionRate N) (3*rate N n) ε L κ ν δ := by
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    after_early_with_shores p hp a ρ ν c₀ small tiny rp narrow vp vl
  have gp : 0 < gain z := by unfold gain; positivity
  have gl : gain z ≤ 1 := by unfold gain; linarith only [zle]
  have res : 0 < 4*share j := by linarith only [low,gp]
  refine ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp signed
  obtain ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,go⟩ :=
    step₁ δ κ dp kp
  refine ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,?_⟩
  intro N hN θ₁ pos smallθ tight degree
  obtain ⟨n₀,f⟩ := go N hN θ₁ pos smallθ tight
  have rat : 0 < (4*share j)^4/10^12 := by positivity
  obtain ⟨B,hB⟩ := exists_nat_ge (3*(N:ℝ)/((4*share j)^4/10^12))
  refine ⟨max n₀ (max B 1),?_⟩
  intro n hn
  obtain ⟨hn₀,rest⟩ := max_le_iff.mp hn
  obtain ⟨hb,nn⟩ := max_le_iff.mp rest
  obtain ⟨c,lam,rho,theta,cost,np,g⟩ := f n hn₀
  have thin : 3*rate N n ≤ (4*share j)^4/10^12 := by
    have le := (div_le_iff₀' rat).mp (hB.trans (Nat.cast_le.mpr hb))
    unfold rate
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr nn)]
    exact le
  refine ⟨c,lam,rho,theta,cost,thin,np,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  have np' : 0 < N := by omega
  have ep : 0 < 3*rate N n := by unfold rate; positivity
  have tp : 0 < protectionRate N := by unfold protectionRate; positivity
  have cp : 0 < c.θ := theta.symm ▸ pos
  have cl : c.θ ≤ 1 := by linarith only [theta,tight,narrow,tiny]
  obtain ⟨D₁,ready⟩ := Stage.large_eventually N M j (by omega) cp cl
    (by linarith only [gl,high]) ep thin tp bpos bs
  refine ⟨J,jmin,β,bpos,bs,M,max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  exact ⟨X,hc,ph.complete hc reg (ready D d₁ k fit lt.le) ((Nat.add_comm _ _).trans split)
    (by rwa [theta]) signed⟩

end
end MultiTotal.Graph

/-! Theorem 5.6 with one choice of the early and late colors.
The degree threshold absorbs the number of final binary rounds
after the choice of the constants and before the input graph. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem theorem_5_6_reconciled (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ κ : ℝ, 0 < δ → 0 < κ → κ + 4*δ ≤ (4*share j)/10000 →
      ∃ z' τ cap L : ℝ, 0 < z' ∧ z' ≤ 1 ∧ 0 < τ ∧ 0 < cap ∧ 1 ≤ L ∧
      TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z)*z' ≤ δ/20 ∧
      (TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z))^2*(3*z') ≤ ((z^2)^2)/400 ∧
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        400*θ₁ < 4*share j →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3*rate N n ≤ (4*share j)^4/10^12 ∧ 3 ≤ N ∧
        6*(3*rate N n) ≤ (c.θ/100000)*(4*share j) ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M : ℕ, ∀ q : ℕ → ℝ,
          (∀ i, 3 ≤ i → i ≤ J → ((N:ℝ)+3)*α i < q i/100) → ∃ D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            Stage.Large (2^k) D N M j c.θ (3*rate N n) (protectionRate N) β ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                ∃ A f, X.LateColors c (2^k) r ν q A f := by
  obtain ⟨cut,pos,limit⟩ := Bits.scale_cutoff (4*85^4) le_rfl vp vl
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    lemma_11_1_reconciled p hp a ρ ν (min c₀ cut) (lt_min small pos) tiny rp narrow vp vl
  obtain ⟨D₁,ready⟩ := limit z zp (le_min_iff.mp small₀).2 _ low
  refine ⟨z,j,zp,(le_min_iff.mp small₀).1,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp signed
  obtain ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,go⟩ :=
    step₁ δ κ dp kp signed
  refine ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,?_⟩
  intro N hN θ₁ positive upper tight degree
  obtain ⟨n₀,f⟩ := go N hN θ₁ positive upper tight degree
  have res : 0 < 4*share j := by unfold share; positivity
  have rat : 0 < (θ₁/100000)*(4*share j)/6 := by positivity
  obtain ⟨B,hB⟩ := exists_nat_ge (3*(N:ℝ)/((θ₁/100000)*(4*share j)/6))
  obtain ⟨B',hb'⟩ := Stage.incidence_costs N zp res
  refine ⟨max (max n₀ (max B 1)) B',?_⟩
  intro n hn
  obtain ⟨first,last⟩ := max_le_iff.mp hn
  obtain ⟨hn₀,rest⟩ := max_le_iff.mp first
  obtain ⟨hb,nn⟩ := max_le_iff.mp rest
  obtain ⟨c,lam,rho,theta,cost,thin,np,g⟩ := f n hn₀
  have quota : 3*rate N n ≤ (θ₁/100000)*(4*share j)/6 := by
    have le := (div_le_iff₀' rat).mp (hB.trans (Nat.cast_le.mpr hb))
    unfold rate
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr nn)]
    exact le
  refine ⟨c,lam,rho,theta,cost,thin,np,by rw [theta]; linarith only [quota],?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,D₀,h⟩ := g α ap
  have np' : 0 < N := by omega
  have ep : 0 < 3*rate N n := by unfold rate; positivity
  have tp : 0 < protectionRate N := by unfold protectionRate; positivity
  have cp : 0 < c.θ := theta.symm ▸ positive
  have cl : c.θ ≤ 1 := by linarith only [theta,tight,narrow,tiny]
  have gl : gain z ≤ 1 := by unfold gain; linarith only [zle]
  obtain ⟨D₂,large⟩ := Stage.large_eventually N M j (by omega) cp cl
    (by linarith only [gl,high]) ep thin tp bpos bs
  refine ⟨J,jmin,β,bpos,bs,M,?_⟩
  intro q apart
  obtain ⟨D₃,pay⟩ := hb' n last np' J q α apart (fun i hi _ => ap i hi)
  refine ⟨max (max D₀ (max D₁ D₂)) D₃,?_⟩
  intro D highD
  obtain ⟨big,d₃⟩ := max_le_iff.mp highD
  obtain ⟨d₀,more⟩ := max_le_iff.mp big
  obtain ⟨d₁,d₂⟩ := max_le_iff.mp more
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,extra,host⟩ := h D d₀
  obtain ⟨w,params⟩ := ready D d₁ k fit
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,large D d₂ k fit lt.le,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,ph⟩ := host G reg mu
  have four : (4:ℝ) ≤ D := size.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) zle)
  exact ⟨X,hc,ph.late hc reg mu cost split half (large D d₂ k fit lt.le) (by
    rw [theta]
    linarith only [quota]) (by rw [theta]; exact degree) signed params (pay D d₃) np
    (by exact_mod_cast four)⟩

end
end MultiTotal.Graph

/-! Theorem 5.7. The degree threshold absorbs the slot and
placement bounds before the input graph is chosen. -/

namespace MultiTotal.Graph

open Slots Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6000000 in
theorem theorem_5_7_reconciled (p : ℕ) (hp : 1 ≤ p)
    (a ρ ν c₀ : ℝ) (small : 0 < c₀) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400) (light : ν = a/4/20)
    (row : 10^9*a*((charge:ℝ)+10) ≤ 1) :
    ∃ (z : ℝ) (j : ℕ), 0 < z ∧ z ≤ c₀ ∧ 100*z ≤ ρ ∧ z^2 ≤ 1 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧ z^2 ≤ weightThreshold z ∧
      40 * weightThreshold z ≤ ν ∧ 12800 * weightThreshold z ≤ ν^2 ∧
      2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ δ κ : ℝ, 0 < δ → 0 < κ → κ + 4*δ ≤ (4*share j)/10000 →
      ∃ z' τ cap L : ℝ, 0 < z' ∧ z' ≤ 1 ∧ 0 < τ ∧ 0 < cap ∧ 1 ≤ L ∧
      TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z)*z' ≤ δ/20 ∧
      (TotalColoring.Selection.lambdaBeta ((z^2)^2) (gain z))^2*(3*z') ≤ ((z^2)^2)/400 ∧
      ∃ (γ₀ b t₀ ε : ℝ) (N₀ : ℕ), 0 < γ₀ ∧ 0 < b ∧ 0 < t₀ ∧ 0 < ε ∧
      ∀ N ≥ N₀, ∀ θ₁ : ℝ, 0 < θ₁ → θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        400*θ₁ < 4*share j →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        3*rate N n ≤ 100*z ∧ 3*rate N n ≤ (4*share j)^4/10^12 ∧ 3 ≤ N ∧
        6*(3*rate N n) ≤ (c.θ/100000)*(4*share j) ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ M : ℕ, ∀ q : ℕ → ℝ,
          (∀ i, 3 ≤ i → i ≤ J → ((N:ℝ)+3)*α i < q i/100) → ∃ D₀ : ℕ,
          ∀ D ≥ D₀, 4 ≤ z^2*D ∧ ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            Stage.Large (2^k) D N M j c.θ (3*rate N n) (protectionRate N) β ∧
            Slots.Scale D (2^k) a z c.lam c.ρ ν c.θ (3*rate N n) ∧
            (∀ u : ℝ, (4*share j)*D/5 ≤ u →
              12*(3*rate N n)*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
              9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ κ*D/10) ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                ∃ A f, X.LateColors c (2^k) r ν q A f ∧ ∃ v u, X.TargetColors c A f v u := by
  have pos : 0 < a := by linarith only [narrow,rp]
  have vp : 0 < ν := by rw [light]; positivity
  have vl : ν ≤ 1 := by linarith only [light,tiny]
  have gp : 0 < (charge:ℝ) := Nat.cast_pos.mpr (by decide)
  let cut := (a/4)^2 / (4*10^9*(charge:ℝ))
  have cp : 0 < cut := by unfold cut; positivity
  obtain ⟨z,j,zp,small₀,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,step₁⟩ :=
    theorem_5_6_reconciled p hp a ρ ν (min c₀ cut) (lt_min small cp) tiny rp narrow vp vl
  have lim : Owners.Limits a charge z (a/4) ρ ν :=
    ⟨pos,tiny,gp.le,row,rfl,light,by linarith only [narrow],zp.le,width,
      (le_div_iff₀' (by positivity)).mp (le_min_iff.mp small₀).2⟩
  refine ⟨z,j,zp,(le_min_iff.mp small₀).1,width,zle,hl,cube,sq,baseV,tinyV,hj,low,high,?_⟩
  intro δ κ dp kp signed
  obtain ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,go⟩ :=
    step₁ δ κ dp kp signed
  refine ⟨z',τ,cap,L,a₁,a₂,a₃,a₄,a₅,a₆,a₇,γ₀,b,t₀,ε,N₀,h₁,h₂,h₃,h₄,?_⟩
  intro N hN θ₁ positive upper tight degree
  obtain ⟨n₀,f⟩ := go N hN θ₁ positive upper tight degree
  have res : 0 < 4*share j := by unfold share; positivity
  have ts : 2*θ₁ ≤ a := by linarith only [tight,narrow,rp]
  obtain ⟨n₁,prep⟩ := Slots.scale_eventually N lim zp positive ts res
  refine ⟨max n₀ n₁,?_⟩
  intro n hn
  obtain ⟨first,last⟩ := max_le_iff.mp hn
  obtain ⟨c,lam,rho,theta,cost,thin,np,quota,g⟩ := f n first
  obtain ⟨D₁,scales⟩ := prep n last
  refine ⟨c,lam,rho,theta,cost,thin,np,quota,?_⟩
  intro α ap
  obtain ⟨J,jmin,β,bpos,bs,M,h⟩ := g α ap
  refine ⟨J,jmin,β,bpos,bs,M,?_⟩
  intro q apart
  obtain ⟨D₀,ok⟩ := h q apart
  refine ⟨max D₀ D₁,?_⟩
  intro D big
  obtain ⟨d₀,d₁⟩ := max_le_iff.mp big
  obtain ⟨size,k,r,fit,least,lt,split,pal,rd,half,large,extra,host⟩ := ok D d₀
  have sc : Slots.Scale D (2^k) a z c.lam c.ρ ν c.θ (3*rate N n) := by
    rw [lam,rho,theta]
    exact scales D d₁ _ fit
  refine ⟨size,k,r,fit,least,lt,split,pal,rd,half,large,sc,extra,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,hc,A,f,late⟩ := host G reg mu
  exact ⟨X,hc,A,f,late,X.target_colors c hc reg sc late split⟩

end
end MultiTotal.Graph

/-! Theorem 5.8. The tolerances of each type are inputs here.
The finite range of types, all scale choices and the degree
threshold precede the choice of graph. -/

namespace MultiTotal.Graph

open Slots Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6400000 in
theorem theorem_5_8_reconciled (a ρ : ℝ) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400)
    (row : 10^9*a*((charge:ℝ)+10) ≤ 1)
    (q : ℕ → ℝ) (qp : ∀ i, 3 ≤ i → 0 < q i) (qs : ∀ i, 3 ≤ i → q i ≤ 1/10) :
    ∃ (z : ℝ) (N n J : ℕ) (c : Cutoffs N n) (α : ℕ → ℝ) (β γ : ℝ),
      0 < z ∧ 100*z ≤ ρ ∧ c.ρ = ρ ∧ 3 ≤ N ∧ 3 ≤ J ∧
      (∀ i, 3 ≤ i → MultiTotal.Typed.Small N (α i) (q i) (z^2) c.ρ) ∧
      ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ p r : ℕ, r+p = D+2 ∧
        Slots.Scale D p a z c.lam c.ρ (a/4/20) c.θ (3*rate N n) ∧
        MultiTotal.Typed.Size N D (z^2) c.ρ ∧
        ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
          [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
          ∃ X : G.Extraction D n N J α z a β γ, X.Conclusions c (weightThreshold z) ∧
            ∃ A f, X.LateColors c p r (a/4/20) q A f ∧ ∃ v u, X.AllColors c q A f v u := by
  obtain ⟨z,j,zp,_,width,_,_,_,_,_,_,_,_,_,step⟩ :=
    theorem_5_7_reconciled 1 le_rfl a ρ (a/4/20) 1 zero_lt_one tiny rp narrow rfl row
  have sp : 0 < 4*share j := by unfold share; positivity
  let δ := (4*share j)/100000
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,γ,_,_,_,N₀,_,_,_,_,prepare⟩ :=
    step δ δ dp dp (by unfold δ; linarith only [sp])
  let N := max N₀ 3
  have hn : N₀ ≤ N := le_max_left _ _
  have np : 0 < N := by unfold N; omega
  have pr : 0 < protectionRate N := by unfold protectionRate; positivity
  let θ := min (protectionRate N/100) (min (ρ/100) ((4*share j)/1000))
  have pos : 0 < θ := by unfold θ; positivity
  have tight : 400*θ < 4*share j := by
    have ub : θ ≤ (4*share j)/1000 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [sp,ub]
  obtain ⟨n,go⟩ := prepare N hn θ pos (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) tight
  obtain ⟨c,_,cr,_,_,_,three,_,choose⟩ := go n le_rfl
  have cp : 0 < c.ρ := by rwa [cr]
  have bp : 0 < z^2 := by positivity
  have bs : z^2 ≤ 1/100 := by
    have small : z ≤ 1/10 := by linarith only [narrow,tiny,width]
    exact (pow_le_pow_left₀ zp.le small 2).trans (by norm_num)
  obtain ⟨α,sm⟩ := MultiTotal.Typed.coefficients N bp cp q qp qs
  obtain ⟨J,lo,β,_,_,_,work⟩ := choose α (fun i hi => (sm i hi).positive)
  obtain ⟨D₀,data⟩ := work q (fun i hi _ => (sm i hi).col)
  obtain ⟨D₁,sz⟩ := MultiTotal.Typed.size_eventually N bp bs cp c.width
  refine ⟨z,N,n,J,c,α,β,γ,zp,width,cr,three,lo,sm,max D₀ D₁,?_⟩
  intro D hd
  obtain ⟨left,right⟩ := max_le_iff.mp hd
  obtain ⟨_,k,r,_,_,_,pal,_,_,_,_,scale,_,host⟩ := data D left
  refine ⟨2^k,r,pal,scale,sz D right,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,concl,A,f,late,v,u,target⟩ := host G reg mu
  obtain ⟨g,w,all,_⟩ := X.all_colors c concl reg scale late mu three sm (sz D right) pal target
  exact ⟨X,concl,A,f,late,g,w,all⟩

end
end MultiTotal.Graph

/-! Theorem 1.3 and the large-degree consequence of Theorems
1.3 and 1.4. The threshold is chosen before the vertex and edge
types, including in the regular case. -/

namespace MultiTotal

open scoped Classical

set_option maxHeartbeats 6000000 in
theorem regular_construction_reconciled :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ D ≥ D₀, ∀ {V E : Type} [Fintype V] [Fintype E]
      (G : Graph V E), (∀ x, G.deg x = D) → G.mu ≤ 2 →
        ∃ B : CoreAssembly G (D+2), B.Ready theorem_2_4 := by
  obtain ⟨a,q,ch⟩ := Assemble.choices
  have ap := ch.positive
  obtain ⟨z,N,n,J,c,α,β,γ,zp,width,_,_,_,tiny,D₁,build⟩ :=
    Graph.theorem_5_8_reconciled a (a/400) ch.tiny (by positivity) le_rfl ch.row q
      (fun i _ => ch.pos i) (fun i _ => ch.small i)
  obtain ⟨D₂,threshold⟩ := ch.eventually N J z
  refine ⟨max 1 (max D₁ D₂),by omega,?_⟩
  intro D hd V E _ _ G reg mu
  obtain ⟨left,right⟩ := max_le_iff.mp (max_le_iff.mp hd).2
  obtain ⟨p,r,pal,sc,sz,host⟩ := build D left
  obtain ⟨X,concl,A,f,_,v,u,all⟩ := host G reg mu
  let e : (Fin r ⊕ Fin p) ≃ Fin (D+2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal])
  have large := threshold D right
  exact X.assemble c A v u e all.proper all.free
    (X.first_application c concl sc ch large width mu all e)
    (X.later_application c concl reg sc ch large width mu all zp sz tiny e)

/-- For all sufficiently large maximum degrees, every finite loopless
multigraph of multiplicity at most two admits a total coloring with
at most two more colors than its maximum degree. -/
theorem theorem_1_3_reconciled : Theorem13 := by
  obtain ⟨D,pos,work⟩ := regular_construction_reconciled
  apply theorem13_of_cores pos
  intro V E _ _ G reg mu large
  exact work G.delta large G reg mu

end MultiTotal
