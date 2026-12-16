import MultiReserve.Paper
import MultiReserve.Choice
import MultiReserve.Selected
import MultiReserve.Scale
import MultiMain.Dyadic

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

/-- The extra information used in Section 11. Both estimates refer to
the initial reserve on the same host as the early coloring. -/
def Tracks (small : I → Prop) (j : ℕ) (θ : ℝ) (R : Finset (H).EdgeType) : Prop :=
  (∃ lab : G.PadVertex P N d → (H).EdgeType → PadClasses.Label (θ*(4*share j)),
    (G.hostClasses P Q small).Refines (θ*(4*share j)) d lab ∧
    ∀ x q, |(Factor.classCount (H) lab R x q : ℝ) -
      share j * Factor.classCount (H) lab univ x q| ≤ 6) ∧
  ∀ i, ∀ x ∈ P.part i,
    |((((H).star R (.inl x)).filter (G.hostReal P Q)).card : ℝ) -
      share j * (G.star (G.keptEdges P) x).card| ≤ 6 ∧
    |((((H).star R (.inl x)).filter (fun e => ¬ G.hostReal P Q e)).card : ℝ) -
      share j * (((H).star univ (.inl x)).filter
        (fun e => ¬ G.hostReal P Q e)).card| ≤ 6

def TrackedChosen (pieces : I → Prop) (j : ℕ) (θ η t ε : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R : Finset (H).EdgeType) (k : ℕ),
    |(k:ℝ) - (4 * share j) / 4 * d| ≤ 3 ∧
    ∀ r s : ℕ, 4*share j*d ≤ s → r + s = d + 2 → r ≤ d → d ≤ 2*r →
      ∃ (F : Finset E) (R' : Finset (H).EdgeType),
        Tracks G P Q pieces j θ R ∧
        Common G P Q A B S R R' F θ η (4*share j) t ε j k r

set_option maxHeartbeats 1500000 in
theorem choose_reserve_with_split {p : ℕ} {β ε : ℝ} [NeZero d]
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    {lab : G.PadVertex P N d → (H).EdgeType → PadClasses.Label (θ*(4*share j))}
    (ref : (G.hostClasses P Q pieces).Refines (θ*(4*share j)) d lab)
    (prior : BalanceBefore pads lab j p β t η)
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ η) (reg : ∀ x, G.deg x = d)
    (nonempty : ∀ i, P.opposite i ≠ i → (P.part i).Nonempty)
    (gm : G.mu ≤ 2) (hm : (H).mu ≤ 2)
    (tp : 0 < t) (tl : t ≤ 1) (ep : 0 < ε) (room : 4 * η * d / ε ≤ d)
    (sc : ∀ u : ℝ, |u - (4*share j) / 4 * d| ≤ 3 →
      BoundaryScale d N (4*share j) η u ∧ 1 ≤ (Real.log d)^2 ∧
        ((N:ℝ)+2)*t*(4*share j) ≤ (Real.log d)^2) :
    TrackedChosen G P Q pieces j θ η t ε := by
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
    exact (divide i x hx false).1
  have initial := ready.initial sp split.regR
  let m := coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)
  let Y := classes G P N d (liftClass (put (X)) (assign S m ε))
  obtain ⟨size,few,short⟩ := eligible G P Q (A := A) (B := B) (S := S)
    (R := R) (u := (k:ℝ)) (D := originalDegree G P N d) (γ := 4*share j)
    (t := t) (l := (Real.log d)^2) initial ss sides pads ep room p
  refine ⟨K',inst,A,B,S,R,k,close,?_⟩
  intro r s hs eq hr half
  obtain ⟨F,R',first,early⟩ := choose Y size few short r s hs eq hr half
  exact ⟨F,R',⟨⟨lab,ref,split.classes⟩,fun i x hx => divide i x hx false⟩,ready,initial,ready.final sp first,first,early⟩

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

def TrackedReserveHost (c : Cutoffs N n) (j : ℕ) (θ η ε : ℝ) : Prop :=
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.TrackedChosen G P B (X.smallPart c) j c.θ η θ ε

end Extraction

set_option maxHeartbeats 1600000 in
theorem reserve_host_with_split {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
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
          X.TrackedReserveHost c j θ (3*rate N n) ε ∧
          ∀ u : ℝ, |u - (4*share j) / 4 * D| ≤ 3 →
            SmallLoss D h (4*share j) L θ ((Real.log D)^2)
              (2*10^8*(D:ℝ)^((1:ℝ)/3)) (2*(Real.log D)^2) u := by
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    theorem_5_3 hn hN α pos c r a γ lam₀ θ gp rp scale small lam width cost hl tiny beta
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
  obtain ⟨Q,pads,host,hm,gap,law,lab,ref,prior⟩ := good
  let _ : NeZero D := ⟨X.positive.ne'⟩
  refine ⟨X,concl,⟨Q,pads,host,hm,gap,law,?_⟩,fun u hu => (sc D db u hu).2.2.2⟩
  refine Stage.choose_reserve_with_split G _ Q pads ref prior bounds geom reg ne mu hm ht ts ep ?_ ?_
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

def TrackedForCounts (pieces : I → Prop) (j r h : ℕ) (θ η t ε L : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    Tracks G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    (Returns S T Y h d L →
      EarlyRoutes G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L)

set_option maxHeartbeats 1200000 in
theorem power_choice_with_split (j : ℕ) (gl : 4*share j ≤ 1/4) {η ε : ℝ}
    (ep : 0 < ε) (et : 0 < η) (room : 72 * η ≤ ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ m r : ℕ,
      4*share j*d ≤ ((2^m:ℕ):ℝ) ∧ (∀ b : ℕ, 4*share j*d ≤ ((2^b:ℕ):ℝ) → m ≤ b) ∧
      ((2^m:ℕ):ℝ) < 2*(4*share j)*d ∧ r+2^m=d+2 ∧ r ≤ d ∧ d ≤ 2*r ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E) (P : Parts I V)
        {N h : ℕ} (Q : G.PadGraphs P N d) {pieces : I → Prop} {θ t L : ℝ},
        TrackedChosen G P Q pieces j θ η t ε → 0 < L → 0 < h →
        10 * (1+L) * (20 + 30/(4*share j)) / (4*share j) ≤ N →
        (∀ u : ℝ, |u - (4*share j) / 4 * d| ≤ 3 →
          SmallLoss d h (4*share j) L t ((Real.log d)^2)
            (2*10^8*(d:ℝ)^((1:ℝ)/3)) (2*(Real.log d)^2) u) →
        TrackedForCounts G P Q pieces j r h θ η t ε L := by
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
