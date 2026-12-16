import MultiMain.SharpPadded
import MultiSurvive.Track
import MultiSurvive.Exterior
import MultiBalance.PaperBalance
import MultiSurvive.Result

/-!
The split of v40, Lemma 7.5, with the upper error needed in Section 11.
Retain the one-sided estimate from the division into factors. Trimming
can only decrease a class count, and restricting the chosen factor to
one copy can only decrease it again. In odd degree at most one artificial
incidence contributes to the comparison count on the doubled host.
-/

namespace MultiTotal.Factor

open Finset TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq I] {G : Graph V E}
    {lab : V → E → I} {j : ℕ}

def UpperClass (G : Graph V E) (R : Finset E) (lab : V → E → I) (j : ℕ) : Prop :=
  ∀ x q, (classCount G lab R x q : ℝ) ≤ share j * classCount G lab univ x q + 3

theorem Sharp.upper_single {R : Finset E} (s : Sharp G univ R lab j) :
    UpperClass G R lab j := by
  intro x q
  linarith only [s.upper x q]

variable [Fintype V] [DecidableEq V] [DecidableEq E]

theorem Sharp.upper_layer {A R : Finset (DoubleEdge V E)} {a : I}
    (s : Sharp (doubleHost G) A R (copyLab lab a) j)
    (copies : Copies (doubleHost G) Prod.snd A (layers univ ∅))
    (hj : 2 ≤ j) (i : Bool) : UpperClass G (layerPart R i) lab j := by
  intro x q
  let B : Finset (DoubleEdge V E) := layers univ ∅
  let H := doubleHost G
  let L := copyLab (V := V) lab a
  have one : (H.star (A \ B) (x,i)).card ≤ 1 :=
    (copies.local_copy H Prod.snd i).extra _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have old : (classCount H L A (x,i) q : ℝ) ≤ classCount H L B (x,i) q + 1 := by
    have loss := (class_sub H (show A ∩ B ⊆ A from inter_subset_left) L (x,i) q).2
    have inc := (class_sub H (show A ∩ B ⊆ B from inter_subset_right) L (x,i) q).1
    have total := retained H A B (x,i)
    exact_mod_cast (show classCount H L A (x,i) q ≤ classCount H L B (x,i) q + 1 by omega)
  have sub : (classCount H L (R ∩ B) (x,i) q : ℝ) ≤ classCount H L R (x,i) q :=
    Nat.cast_le.mpr (class_sub H inter_subset_left L (x,i) q).1
  obtain ⟨pos,small⟩ := share_small hj
  have bound : (classCount H L (R ∩ B) (x,i) q : ℝ) ≤
      share j * classCount H L B (x,i) q + 3 := by
    have raw : (classCount H L R (x,i) q : ℝ) - share j * classCount H L A (x,i) q ≤ 2 :=
      s.upper _ _
    linarith only [sub,raw,mul_le_mul_of_nonneg_left old pos.le,small]
  have full := layer_class G (lab := lab) (a := a) (layers univ ∅) i x q
  rw [inter_self,layer_full] at full
  unfold H L B at bound
  rwa [layer_class,full] at bound

end
end MultiTotal.Factor

namespace MultiTotal.Protect

open Finset Factor TotalColoring.Host
open scoped Classical
noncomputable section

/-- Choose the same two factors as in sharp_prior, retaining both estimates. -/
theorem shore_prior (τ : ℝ) (j N : ℕ) (hj : 2 ≤ j) (np : 0 < N)
    (β : ℝ) (bp : 0 < β) (le : β ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E C : Type} [Fintype V] [Fintype E]
      [DecidableEq V] [DecidableEq E] [Fintype C] {X Z : C → Type}
      [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
      (G : Graph V E) (emb : ∀ i, (X i ⊕ Z i) ↪ V)
      (lab : V → E → PadClasses.Label τ),
      (∀ x, G.deg x = d) → G.mu ≤ 2 → G.HostGap d N β →
      Separate emb → (∀ i, Fintype.card (X i ⊕ Z i) ≤ 2001*N*d) →
      ∃ s : Prior G emb lab N d j β, ∀ i,
        SharpCopy G (s.reserve i) lab j ∧ UpperClass G (s.reserve i) lab j := by
  obtain ⟨B,choose⟩ := sharp_factors (PadClasses.Label τ) j hj β N bp le (Nat.cast_pos.mpr np)
  obtain ⟨C,del⟩ := Graph.pad_deletions N np β bp
  refine ⟨max 1 (max B C),?_⟩
  intro d hd V E I _ _ _ _ _ X Z _ _ G emb lab reg mu gap sep size
  obtain ⟨dp,big⟩ := max_le_iff.mp hd
  obtain ⟨db,dc⟩ := max_le_iff.mp big
  have cap : ((N*d:ℕ):ℝ) ≤ (N:ℝ)*d := (Nat.cast_mul _ _).le
  rcases Nat.even_or_odd d with he | ho
  · have init : Initial G univ d (N*d) β := by
      intro S hs
      rw [Factor.count,inter_univ]
      exact (gap S hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
    obtain ⟨R,H,k,h,full,s⟩ := choose d db G univ lab reg he le_rfl (Nat.le_succ _) cap init
    exact ⟨.even he R H k h full (full.on_original G),fun _ => ⟨s.single,s.upper_single⟩⟩
  · obtain ⟨M,B',Y,deleted⟩ := del d dc G emb reg mu gap sep size
    have regular := regular_layers G reg deleted.degree
    have copies := copies_layers G deleted.degree
    have even : Even (d-1) := by
      obtain ⟨m,hm⟩ := ho
      exact ⟨m,by omega⟩
    obtain ⟨R,H,k,h,full,s⟩ := choose d db (doubleHost G) _ (copyLab lab (false,none))
      regular even (by omega) (by omega) cap (initial_layers G deleted.degree gap)
    exact ⟨.odd ho M B' Y R H k h deleted (mu_doubleHost G mu) regular copies full
      (full.on_layer G copies dp hj), fun i =>
        ⟨s.layer copies full.jump hj i,s.upper_layer copies hj i⟩⟩

end
end MultiTotal.Protect

namespace MultiTotal.Stage

open Finset Graph Factor TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q

/-- The extra upper bound refers to the same reserve as Tracks. -/
structure ShoreSplit (small : I → Prop) (j : ℕ) (θ : ℝ) (R : Finset (H).EdgeType) : Prop where
  track : Tracks G P Q small j θ R
  total : ∀ v, share j * d - 4 ≤ (((H).star R v).card : ℝ)
  upper : ∃ lab, (G.hostClasses P Q small).Refines (θ*(4*share j)) d lab ∧
    UpperClass (H) R lab j

end
end MultiTotal.Stage

namespace MultiTotal.Graph

open Finset Factor TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

/-- Both original copies have the required estimates before protection. -/
theorem shore_padded (θ : ℝ) (hp : 0 < θ) (j N : ℕ) (hj : 2 ≤ j) (np : 0 < N)
    (β : ℝ) (bp : 0 < β) (le : β ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
      (G : Graph V E) (P : Parts I V) (Q : G.PadGraphs P N d) (small : I → Prop),
      (∀ i, PadSpec N d (G.padDemand P N d i) (Q i)) →
      (∀ x, (G.padHost P Q).deg x = d) → (G.padHost P Q).mu ≤ 2 →
      (G.padHost P Q).HostGap d N β →
      ∃ lab, (G.hostClasses P Q small).Refines (θ*(4*share j)) d lab ∧
        ∃ prior : Protect.Prior (G.padHost P Q) (G.padEmbed P N d) lab N d j β,
          ∀ b, Stage.ShoreSplit G P Q small j θ (prior.reserve b) := by
  have tp : 0 < θ*(4*share j) := by unfold share; positivity
  obtain ⟨D,go⟩ := Protect.shore_prior (θ*(4*share j)) j N hj np β bp le
  refine ⟨max D 1,?_⟩
  intro d hd V E I _ _ _ G P Q small pads reg mu gap
  obtain ⟨large,dp⟩ := max_le_iff.mp hd
  obtain ⟨lab,ref,code⟩ := (G.hostClasses P Q small).core_labels tp dp (fun x => (reg x).le)
  obtain ⟨prior,sharp⟩ := go d large (G.padHost P Q) (G.padEmbed P N d) lab reg mu gap
    (G.padEmbed_sep P N d) (fun i => (pads i).order)
  refine ⟨lab,ref,prior,?_⟩
  intro b
  have split := prior.original b
  refine ⟨⟨⟨lab,ref,split.classes⟩,?_⟩,?_,⟨lab,ref,(sharp b).2⟩⟩
  · intro i x hx
    have here : ¬ (G.hostClasses P Q small).exterior (.inl x) := by
      rintro ⟨y,eq,ext⟩
      exact ext i (Sum.inl.inj eq ▸ hx)
    have both := (sharp b).1.complement (.inl x) (G.hostReal P Q) (code _ here)
    rw [G.hostReal_card P Q] at both
    exact both
  · intro v
    have total : prior.k ≤ ((G.padHost P Q).star (prior.reserve b) v).card + 1 := by
      rcases split.regR v with h | h <;> omega
    have tot : (prior.k : ℝ) ≤ ((G.padHost P Q).star (prior.reserve b) v).card + 1 := by
      exact_mod_cast total
    linarith only [split.degrees.low,tot]

end
end MultiTotal.Graph

/-!
The reserve outside a small core in v40, Section 11, lines 5618–5628.
A heavy paired core uses two disjoint classes, each with upper error
at most three. A light core costs at most its entire size. The degree
of the restricted reserve loses at most four more units in either case.
-/

namespace MultiTotal.Stage

open Finset Graph Factor PadClasses Walk TotalColoring.Host TotalColoring.Reserve
open scoped Classical
noncomputable section

section Classes

variable {V E I : Type} [Fintype E] [Fintype I] [DecidableEq E] {G : Graph V E}
    {C : PadClasses G I} {d j : ℕ} {R : Finset E} {x : V} {i : I} {τ : ℝ}
    {lab : V → E → Label τ}
    (ref : C.Refines τ d lab) (cl : UpperClass G R lab j) (hx : C.exterior x)

include ref cl hx

theorem shore_upper_three (hi : i ∈ C.heavy τ d x) :
    ((R ∩ C.shore x i).card : ℝ) ≤ share j * (C.shore x i).card + 3 := by
  rcases (C.shore x i).eq_empty_or_nonempty with h | ⟨e,he⟩
  · simp [h]
  · have c := cl x (lab x e)
    rwa [ref.count hx hi he R,ref.count hx hi he univ,univ_inter] at c

theorem core_upper_six (hi : i ∈ C.heavy τ d x) :
    ((R ∩ C.core x i).card : ℝ) ≤ share j * (C.core x i).card + 6 := by
  have one := shore_upper_three ref cl hx hi
  by_cases fixed : C.parts.opposite i = i
  · have same : C.core x i = C.shore x i := by
      ext e
      rw [C.mem_core,fixed,or_self]
    rw [same]
    linarith only [one]
  have two := shore_upper_three ref cl hx ((C.heavy_opposite x i).mpr hi)
  have dis : Disjoint (C.shore x i) (C.shore x (C.parts.opposite i)) :=
    disjoint_left.mpr fun _ l r => fixed (C.shore_unique r l)
  have whole : C.core x i = C.shore x i ∪ C.shore x (C.parts.opposite i) := by
    ext e
    rw [C.mem_core,mem_union]
  rw [whole,inter_union_distrib_left,card_union_of_disjoint
    (dis.mono inter_subset_right inter_subset_right),card_union_of_disjoint dis,
    Nat.cast_add,Nat.cast_add]
  linarith only [one,two]

end Classes

theorem core_initial_ten {V E I : Type} [Fintype E] [Fintype I] [DecidableEq E]
    {G : Graph V E} {C : PadClasses G I} {d j : ℕ} {R : Finset E} {x : V} {i : I}
    {θ γ : ℝ} {lab : V → E → Label (θ * γ)}
    (ref : C.Refines (θ * γ) d lab) (cl : UpperClass G R lab j)
    (tot : share j * d - 4 ≤ ((G.star R x).card : ℝ))
    (hx : C.exterior x) (hi : C.small i) (eq : γ = 4*share j) (ts : θ ≤ 1)
    (few : ((C.core x i).card : ℝ) ≤ (1-θ/2)*d) :
    θ*γ*d/8 - 10 ≤ ((G.star R x \ C.core x i).card : ℝ) := by
  have within : G.star R x ∩ C.core x i = R ∩ C.core x i := by
    ext e
    rw [mem_inter,mem_inter,G.mem_star]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(C.mem_core.mp h.2).elim
      (fun he => (C.mem_shore.mp he).1) (fun he => (C.mem_shore.mp he).1)⟩,h.2⟩⟩
  have sum := congrArg (Nat.cast : ℕ → ℝ)
    (card_sdiff_add_card_inter (G.star R x) (C.core x i))
  rw [within,Nat.cast_add] at sum
  have nn : 0 ≤ share j := by unfold share; positivity
  by_cases heavy : θ * γ * d / 100 ≤ ((C.core x i).card : ℝ)
  · have hit : i ∈ C.heavy (θ * γ) d x :=
      mem_filter.mpr ⟨mem_univ _,Or.inl hi,heavy⟩
    have upper := core_upper_six ref cl hx hit
    rw [eq]
    linarith only [tot,sum,upper,mul_le_mul_of_nonneg_left few nn]
  · have cheap : ((R ∩ C.core x i).card : ℝ) ≤ (C.core x i).card :=
      Nat.cast_le.mpr (card_le_card inter_subset_right)
    have pos := mul_nonneg nn (Nat.cast_nonneg (α := ℝ) d)
    rw [eq] at heavy ⊢
    linarith only [tot,sum,cheap,lt_of_not_ge heavy,pos,mul_le_mul_of_nonneg_right ts pos]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    {G : Graph V E} {P : Parts I V} {d N j r : ℕ} {Q : G.PadGraphs P N d}
    {small : I → Prop} {R : Finset (G.padHost P Q).EdgeType} {θ : ℝ} {x : V} {i : I}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

set_option maxHeartbeats 850000 in
theorem ShoreSplit.initial (split : ShoreSplit G P Q small j θ R)
    (hx : P.exterior x) (hi : small i) (ts : θ ≤ 1)
    (few : G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ/2)*d) :
    θ*(4*share j)*d/8 - 10 ≤
      (((H).star R (.inl x) \ (G.hostClasses P Q small).core (.inl x) i).card : ℝ) := by
  obtain ⟨lab,ref,cl⟩ := split.upper
  rw [← G.hostCore_count P Q small hx i] at few
  exact core_initial_ten (G := H) (C := G.hostClasses P Q small) (R := R)
    (θ := θ) (γ := 4*share j) (lab := lab) (j := j) (d := d) (x := .inl x) (i := i)
    ref cl (split.total _) ⟨x,rfl,hx⟩ hi rfl ts few

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {F : Finset E} {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)} {p : ℕ} {η κ δ : ℝ}

set_option maxHeartbeats 850000 in
theorem Remaining.outside_ten (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (split : ShoreSplit G P Q small j θ R) (hx : P.exterior x) (hi : small i) (ts : θ ≤ 1)
    (few : G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ/2)*d)
    (tp : 0 ≤ θ) (size : (p:ℝ) ≤ 2*(4*share j)*d)
    (scale : 10 + 3*(d:ℝ)^((7:ℝ)/8) ≤ θ*(4*share j)*d/40) :
    θ*p/20 ≤ ((Odd.away (H₀) ((P.part i ∪ P.part (P.opposite i)).map (f)) ((f) x) ∩
      surviving G P Q R Z).card : ℝ) := by
  have initial := split.initial hx hi ts few
  have loss := rem.outside_loss small hx i
  linarith only [mul_le_mul_of_nonneg_left size tp,scale,initial,loss]

end
end MultiTotal.Stage

/-!
Select the reserve before the exceptional sets and the early matchings.
The host carries the bound of Section 11 together with the choices of
Theorems 5.2 and 5.3. All degree thresholds precede the input graph.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve
open scoped Classical
noncomputable section

section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {d N j p : ℕ} [NeZero d] {θ θ₁ η β τ : ℝ} {P : Parts I V} {B : G.PadGraphs P N d}
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (B i))
    (lab : G.PadVertex P N d → (G.padHost P B).EdgeType → PadClasses.Label τ)

def ShoreBefore (small : I → Prop) (j p : ℕ) (β θ θ₁ η : ℝ) : Prop :=
      ∃ prior : Prior (G.padHost P B) (G.padEmbed P N d) lab N d j β,
        (∀ b, Stage.ShoreSplit G P B small j θ₁ (prior.reserve b)) ∧
        ∀ {K : Type} [Fintype K] (Y : K → Finset (G.PadVertex P N d)),
          (∀ k, (Y k).card ≤ d) → (∀ v, (univ.filter fun k => v ∈ Y k).card ≤ d^p) →
          (∀ k, ∀ v ∈ Y k, v ∉ (G.pruneLayout pads).short) →
          ∀ r s : ℕ, 4*share j*d ≤ s → r + s = d + 2 → r ≤ d → d ≤ 2*r →
            ∃ (F : Finset E) (R : Finset (G.padHost P B).EdgeType),
              FirstProperty G P B F (prior.reserve false) R j prior.k (θ*(4*share j)) ∧
              Stage.BalancedEarly G P B (G.liftNames P B F) R Y r (4*share j) η

end

namespace Extraction

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def ShoreHost (c : Cutoffs N n) (j p : ℕ) (θ η : ℝ) : Prop :=
  letI : NeZero D := ⟨X.positive.ne'⟩
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    ∃ lab, (G.hostClasses P B (X.smallPart c)).Refines (c.θ*(4*share j)) D lab ∧
      ShoreBefore pads lab (X.smallPart c) j p β θ c.θ η

theorem ShoreHost.balance {c : Cutoffs N n} {j p : ℕ} {θ η : ℝ}
    (h : X.ShoreHost c j p θ η) :
    X.BalanceHost c (c.θ*(4*share j)) j p θ η := by
  obtain ⟨B,pads,host,mu,gap,law,lab,ref,prior,split,early⟩ := h
  exact ⟨B,pads,host,mu,gap,law,lab,ref,prior,fun i x hx b => (split b).track.2 i x hx,early⟩

end Extraction

set_option maxHeartbeats 3000000 in
theorem shore_host {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (area : 8 ≤ (N:ℝ)*(4*share j)) (upper : 4*share j ≤ 1)
    (thin : 4*θ+13*c.θ < 1/(N:ℝ))
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ)) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.ShoreHost c j p θ (3*rate N n) := by
  have g : 0 < 4*share j := by unfold share; positivity
  have np : 0 < N := by omega
  have nt : 2 ≤ N := by omega
  have ep : 0 ≤ 3*rate N n := by unfold rate; positivity
  have es := virtual_small hN (mul_pos ht g) reserve
  have us : c.θ ≤ 1 := by linarith only [c.spread,c.width]
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    prepare_factors hn np α pos c r a γ lam₀ gp rp scale small lam width cost hl tiny beta
      (c.θ*(4*share j)) (mul_pos up g) j hj
  obtain ⟨B,go⟩ := ready N j p hj hp ht ts up us ep es bp (mul_pos up g)
  obtain ⟨S,choose⟩ := shore_padded c.θ up j N hj np β bp (by linarith only [bs])
  obtain ⟨C,schedule⟩ := Stage.schedule N (p+3+3) nt θ (4*share j) β ht g upper area bp
    (by linarith only [bs])
  obtain ⟨L,pad⟩ := eventually_ready (L := N) (by exact_mod_cast (show 1 ≤ N by omega))
  obtain ⟨U,near⟩ := Stage.neighbor_scale N θ (4*share j) nt ht g upper
  obtain ⟨W,side⟩ := Stage.difference_scale N (4*share j) g
  obtain ⟨Z,balance⟩ := Stage.balance_scale N (4*share j) (η := 3*rate N n)
    (by linarith only [cost,scale,small])
  refine ⟨J,jmin,β,bp,bs,max (max (max A B) (max S C)) (max (max L U) (max W (max Z 4))),?_⟩
  intro V E _ _ G _ D hd reg mult
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨ha,hb⟩,hs,hc⟩,⟨hl',hu⟩,hw,hz,four⟩ := hd
  obtain ⟨X,concl,Q,pads,host,mu,gap,law,_⟩ := extract G D ha reg mult
  obtain ⟨lab,ref,prior,split⟩ := choose D hs G _ Q (X.smallPart c) pads host mu gap
  let _ : NeZero D := ⟨X.positive.ne'⟩
  obtain ⟨u,sch⟩ := schedule D hc
  have bounds := X.later.host_bounds (X.later.tests c) X.bound X.positive X.first
    (by linarith only [width,c.width]) small (small_rate c) (initial_small c)
    (fun z _ => (X.later.threshold c (X.later.few c) z).2)
  have geom := X.geometry c concl reg mult four (η := 3 * rate N n) le_rfl
  have low : 3 * rate N n ≤ 1 := by linarith only [cost,width,c.width]
  refine ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,prior,split,?_⟩
  intro K _ Y size few away e s late sum ed half
  have modif := Protect.modify pads prior (go D hb) ⟨geom,reg,mult,host,size,few⟩ mu ref away
  obtain ⟨F,f,A',_,done⟩ := run_host pads prior modif sch ht late sum ed (by omega)
    (pad D hl') bounds geom low reg host mu size few
  obtain ⟨first,C₀,q,l,costs,_,one,support,cols⟩ := done false
  refine ⟨F,_,first,Stage.balance_early G _ Q (pad D hl') bounds reg host pads np g half
    (balance D hz) ?_⟩
  refine Stage.finish_colors G _ Q (C := C₀) (pad D hl') bounds geom low reg host pads size
    (near D hu) (side D hw) nt g upper area thin reserve costs
    (Stage.initial_costs G _ Q one ?_) ed ?_
  · rcases support with none | ⟨A₁,B₁,Y₁,h,supp⟩
    · exact Or.inl none
    · refine Or.inr ⟨A₁,B₁,Y₁,?_,supp⟩
      convert h using 1
  · exact cols

end
end MultiTotal.Graph

/-!
Use the estimate with loss ten to verify the exterior test for
the simultaneous attachment in Lemma 11.1. The other tests and the
common degree threshold are unchanged.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r j k p h m : ℕ} {Q : G.PadGraphs P N d}
    {β η t θ ε κ δ u L : ℝ} {F : Finset E} {R R' F₀ : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "M" => narrow (H) (X) R
local notation "f" => original G P N d

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {e : ↥(active G P N d) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)} {small : I → Prop}
    [DecidableRel G.underlying.Adj]

set_option maxHeartbeats 650000 in
theorem Joint.lemma_11_1_ten
    (data : Joint G P Q (X) A B S e F₀ R' r h u (4*share j) η L T)
    (c : Common G P Q A B S R R' F θ η (4*share j) t ε j k r)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (host : ∀ v, (H).deg v = d) (scale : LateScale d N m (4*share j) η t)
    (changes : SiteCounts (H₀) (fun a => narrow (H) (X) (T a)) Z (testPart G P N d) m d)
    (thin : ∀ a, (H₀).Matching (Z a)) (sep : Pairwise fun a b => Disjoint (Z a) (Z b))
    (psum : p+r = d+2) (split : ShoreSplit G P Q small j θ R)
    (geo : G.SmallBounds P small d θ η) (gap : (H).HostGap d N β)
    (budget : Budget p d N k θ (4*share j) η β)
    (tiny : 400*θ < 4*share j) (large : 6 ≤ (d:ℝ)^((7:ℝ)/8))
    (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) (cost : κ + 4*δ ≤ (4*share j)/10000) :
    Result G P Q small Z R p j k θ η β := by
  obtain ⟨J,inst,W,apart,parts,all⟩ := picks G P N d small θ
  let D := discard G P Q W (uncolored Z)
  have sub : D ⊆ uncolored Z := discard_sub G P Q W (uncolored Z)
  have credit := data.compensate_sub c rem host scale changes thin sep psum sub
  have input : Attach.Input (H₀) D ((M) ∩ D) W p d (θ/100000) (4*share j) η β k (price d) := by
    refine ⟨budget.scale,apart,(induced_mu (H) (X)).trans c.setting.hm,?_,
      inter_subset_right,fun v _ => credit v,?_,budget.power,?_,budget.spare,?_,?_⟩
    · intro v _
      have h : (H₀).star D v ⊆ (H₀).star (uncolored Z) v := filter_subset_filter _ sub
      exact (Nat.add_le_add (card_le_card h) (le_refl 1)).trans
        (rem.degree_lt c budget.scale.positive psum v)
    · intro U _ few
      have bound := reserve_gap G P Q (D := (M) ∩ D)
        c.first gap budget.bp.le budget.gap budget.order inter_subset_left U few
      refine le_trans (le_of_eq ?_) bound
      refine congrArg (fun T : Finset (H₀).EdgeType => 2 * (T.card:ℝ)) ?_
      ext edge
      simp only [mem_inter]
    · exact mul_nonneg (by linarith only [budget.bs]) (Nat.cast_nonneg _)
    · intro l _ v _
      have test : 4*(θ/100000)*p ≤ (p:ℝ) - ((H₀).star D v).card ∨
          12*(θ/100000)*p ≤ ((Odd.away (H₀) (W l) v ∩ D).card:ℝ) := by
        by_cases out : ∃ x, v = (f) x ∧ P.exterior x
        · obtain ⟨x,rfl,hx⟩ := out
          obtain ⟨i,hi,eq⟩ := parts l
          have away := rem.outside_ten split hx hi.1 budget.small
            (hi.outside geo budget.pos.le hx) budget.pos.le budget.size
            (by linarith only [budget.outer])
          rw [eq]
          exact free_outside (H₀) (R := surviving G P Q R Z) (v := (f) x)
            (p := p) (a := θ/100000) (s := θ) sub inter_subset_right
            (Nat.le_of_succ_le (rem.degree_lt c budget.scale.positive psum _)) away
            (by linarith only [budget.pos])
        refine free_inside (H₀) (R := M) (W := W l) (v := v) (a := θ/100000)
          (credit v) ?_ budget.room
        exact few_toward G P Q (R := R) (small := small) c.setting.reg c.setting.bounds
          split.track c.first.low W (uncolored Z) l v (fun x eq hx => out ⟨x,eq,hx⟩)
      rcases test with ha | hb
      · exact Or.inl ha
      refine Or.inr (hb.trans_eq (congrArg (fun T : Finset (H₀).EdgeType => (T.card:ℝ)) ?_))
      ext edge
      simp only [mem_inter]
    · intro l
      obtain ⟨i,hi,eq⟩ := parts l
      exact tests W geo split.track budget rem large c thin sep psum tiny tail cost hi eq
  exact ⟨J,inst,W,parts,all,translate_discard G P Q W (uncolored Z),input,input.assemble⟩

end
end MultiTotal.Stage
