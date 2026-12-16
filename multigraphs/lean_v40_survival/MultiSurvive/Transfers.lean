import MultiSurvive.Routing
import MultiTransfer.Affordable
import MultiTransfer.Contact
import MultiTransfer.Host
import MultiTransfer.VisitsStarts
import MultiTransfer.Exterior
import MultiPath.Paper
import MultiTransfer.Paper
import MultiBalance.PaperChoices
import MultiTransfer.Roots
import MultiTransfer.Reach
import MultiTransfer.Branches
import MultiTransfer.Extracted
import MultiTransfer.Theorem
import MultiTransfer.Local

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

def TrackedPathTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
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
theorem TrackedPaths.transfers (p : TrackedPaths G P Q pieces j r h m θ η t ε L z cap τ)
    (contacts : First.Contacts G.underlying d σ O W) (away : ∀ x ∈ O, P.exterior x)
    (host : ∀ x, (H).deg x = d) (np : 0 < N)
    (row : τ+5*cap ≤ 1/2) (ht : 0 < scale) (pos : 0 ≤ σ) (tiny : 100*σ ≤ scale^3/100)
    (ready : Affordable d r (flowLength (4*share j) L h) N (4*share j) ε τ
      (2048*10^8/L) κ ν scale (100*σ))
    (bounds : ∀ u : ℝ, (4*share j)*d/5 ≤ u →
      12*η*d + 2*(Real.log d)^2 ≤ ε*u/2 ∧
      9 * (4 * η * d / ε) + allowance d ≤ κ*d/10) :
    TrackedPathTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale O W := by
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

def TrackedTransferHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.TrackedPathTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ)
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem TrackedPathHost.transfers (ph : X.TrackedPathHost c j r h m t η ε L z cap τ)
    (rate : 3 * Selection.rate N n ≤ 100 * σ) (np : 0 < N)
    (row : τ+5*cap ≤ 1/2) (ht : 0 < weightThreshold σ) (pos : 0 ≤ σ)
    (tiny : 100*σ ≤ (weightThreshold σ)^3/100)
    (ready : Walk.Affordable D r (Walk.flowLength (4*TotalColoring.Reserve.share j) L h)
      N (4*TotalColoring.Reserve.share j) ε τ (2048*10^8/L) κ ν (weightThreshold σ) (100*σ))
    (bounds : ∀ u : ℝ, (4*TotalColoring.Reserve.share j)*D/5 ≤ u →
      12*η*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
      9 * (4 * η * D / ε) + Stage.allowance D ≤ κ*D/10) :
    X.TrackedTransferHost c j r h m t η ε L z cap τ κ ν := by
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

def TrackedLocalTransfers (pieces : I → Prop) (j r h m : ℕ) (θ η t ε L z cap τ κ ν scale : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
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
theorem TrackedPathTransfers.local_tests (p : TrackedPathTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale O W)
    (contacts : First.Contacts G.underlying d σ O W) (host : ∀ x, (H).deg x = d)
    (np : 0 < N) (rd : r ≤ d) (targets : G.PadBounds P N d → ∀ s ∈ W, s.card ≤ (N+2)*d) :
    TrackedLocalTransfers G P Q pieces j r h m θ η t ε L z cap τ κ ν scale O W := by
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

def TrackedLocalHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.TrackedLocalTransfers G P B (X.smallPart c) j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ)
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem TrackedTransferHost.local_tests (ph : X.TrackedTransferHost c j r h m t η ε L z cap τ κ ν)
    (rate : 3 * Selection.rate N n ≤ 100 * σ) (np : 0 < N) (rd : r ≤ D) :
    X.TrackedLocalHost c j r h m t η ε L z cap τ κ ν := by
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
theorem theorem_5_4_with_split (p : ℕ) (hp : 1 ≤ p)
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
                X.TrackedLocalHost c j r (Stage.routingTime (4*share j) b t₀ γ₀ β) M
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
    path_host_with_split pn hn α pos c z a γ₀ (weightThreshold z) (protectionRate N)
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
