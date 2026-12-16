import Overfull.PartitionProjection
import MultiTotalNext.DenseSheet

/-! Ordinary and bipartite pieces, with an absolute bound on the exception count.
Adapted from V64CoreProjection in Overfull,
commit 318aa42fafb03caed4bfacd8c680791283c40fe3. -/

namespace Overfull.V64.WidePartition

open Overfull.V64.WeightedPartition

open Finset Overfull.Partition Overfull.DoubleCover Overfull.V64.WeightedRefinement
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

private theorem row_eq_shore (W : Finset (V × Bool)) (u : V) (b : Bool) :
    row (sheetWeight G) W (u,b) = ∑ v ∈ baseSide W (!b), G.multiplicity u v := by
  calc
    _ = ∑ z : V × Bool, if z ∈ W then sheetWeight G ((u,b),z) else 0 := by simp [row]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      cases b <;> simp [sheetWeight, baseSide, sum_filter]

private theorem row_le_shore (W : Finset (V × Bool)) {r : ℕ} (hr : 0 < r)
    (cap : G.MultiplicityLE r) (u : V) (b : Bool) :
    (row (sheetWeight G) W (u,b) : ℝ)/r ≤ (baseSide W (!b)).card := by
  rw [row_eq_shore]
  apply (div_le_iff₀ (by exact_mod_cast hr : (0:ℝ) < r)).mpr
  simpa using sum_le_sum (s := baseSide W (!b)) (fun v _ => (show (G.multiplicity u v : ℝ) ≤ r by
    exact_mod_cast cap u v))

private theorem shore_large (W : Finset (V × Bool)) (live : W.Nonempty) {k : ℝ} (kp : 0 < k)
    {r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (degrees : ∀ x ∈ W, k ≤ (row (sheetWeight G) W x : ℝ)/r) (b : Bool) :
    k ≤ (baseSide W b).card := by
  have large (u : V) (c : Bool) (hc : (u,c) ∈ W) :
      k ≤ (baseSide W (!c)).card := (degrees _ hc).trans (row_le_shore G W hr cap u c)
  obtain ⟨⟨u,c⟩,hu⟩ := live
  by_cases eq : (!c) = b
  · simpa [eq] using large u c hu
  · have eq' : c = b := by cases b <;> cases c <;> simp_all
    have nonempty : (baseSide W (!c)).Nonempty := card_pos.mp
      (by exact_mod_cast (kp.trans_le (large u c hu)))
    obtain ⟨v,hv⟩ := nonempty
    have other := large v (!c) (mem_filter.mp hv).2
    simpa [eq'] using other

variable {J : SimpleGraph V} [DecidableRel J.Adj]

/-- Every odd walk in a fixed cell projects to a walk in its ordinary core,
with both endpoints prescribed, including equal endpoints. -/
private theorem fixed_walks (W : Finset (V × Bool)) (fixed : DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W)
    {B : ℝ} {L : ℕ} (odd : Odd L)
    (rich : ∀ x y : W, x.val.2 ≠ y.val.2 → B ≤
      (((cover J).induce (↑W : Set (V × Bool))).finsetWalkLength L x y).card)
    (u v : shore (↑W : Set (V × Bool)) false) :
    B ≤ ((J.induce (shore (↑W : Set (V × Bool)) false)).finsetWalkLength L u v).card := by
  let A : Set (V × Bool) := W
  let J' := (cover J).induce A
  let H := J.induce (shore A false)
  let e := fixedCellIso J A fixed
  let x := e.symm (u,false)
  let y := e.symm (v,after L false)
  have different : x.val.2 ≠ y.val.2 := by
    change false ≠ after L false
    obtain ⟨k,hk⟩ := odd
    rw [hk, after_odd]
    decide
  have eq : (J'.finsetWalkLength L x y).card = (H.finsetWalkLength L u v).card := by
    rw [← J'.card_set_walk_length_eq, ← H.card_set_walk_length_eq]
    exact Fintype.card_congr (ordinaryCellWalkEquiv J A fixed u v false L)
  exact (rich x y different).trans_eq (congrArg Nat.cast eq)

private theorem crossing_walks (W : Finset (V × Bool)) (apart : Disjoint (W : Set (V × Bool)) (DoubleCover.flip ⁻¹' W))
    {B : ℝ} {L : ℕ} (rich : ∀ x y : W, x.val.2 ≠ y.val.2 → B ≤
      (((cover J).induce (↑W : Set (V × Bool))).finsetWalkLength L x y).card)
    (u : shore (↑W : Set (V × Bool)) false) (v : shore (↑W : Set (V × Bool)) true) :
    B ≤ ((crossingGraph J (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).finsetWalkLength
      L ⟨u.val,Or.inl u.property⟩ ⟨v.val,Or.inr v.property⟩).card := by
  let A : Set (V × Bool) := W
  let J' := (cover J).induce A
  let H := crossingGraph J (shore A false) (shore A true)
  let x : W := ⟨(u.val,false),u.property⟩
  let y : W := ⟨(v.val,true),v.property⟩
  let e := exchangedCellIso J A apart
  have eq : (J'.finsetWalkLength L x y).card = (H.finsetWalkLength L (e x) (e y)).card := by
    rw [← J'.card_set_walk_length_eq, ← H.card_set_walk_length_eq]
    exact Fintype.card_congr (exchangedCellWalkEquiv J A apart x y L)
  exact (rich x y (by change false ≠ true; decide)).trans_eq (congrArg Nat.cast eq)

/-- Each listed cell represents its negative shore in the base partition.
A fixed cell represents an ordinary core. A pair exchanged by the sheet swap
represents the two disjoint parts of one bipartite core. -/
structure WideCorePartition {r Δ : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (s : WalkScale) (ξ : ℝ) where
  exceptional : Finset V
  parts : Finset (Finset (V × Bool))
  exceptional_size : (exceptional.card : ℝ) ≤ ξ
  covers : ∀ v, v ∉ exceptional ↔ ∃! W, W ∈ parts ∧ v ∈ baseSide W false
  outside : ∀ v ∈ exceptional, ∀ W ∈ parts, v ∉ baseSide W false
  exchange_closed : ∀ W ∈ parts, W.map exchange.toEmbedding ∈ parts
  shape : ∀ W ∈ parts, DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W ∨ Disjoint (W : Set (V × Bool)) (DoubleCover.flip ⁻¹' W)
  size : ∀ W ∈ parts, ∀ b, (Δ : ℝ)/r - ξ ≤ (baseSide W b).card ∧
    0 < (baseSide W b).card
  degree : ∀ W ∈ parts, ∀ b, ∀ u ∈ baseSide W b,
    (Δ : ℝ) - r*ξ ≤ ∑ v ∈ baseSide W (!b), (G.multiplicity u v : ℝ)
  ordinary : ∀ W ∈ parts, DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W → ∀ u v : shore (↑W : Set (V × Bool)) false,
    s.b*(Fintype.card V : ℝ)^(s.length-1) ≤ (((WeightedWalks.heavyGraph
      (WeightedWalks.bundleWeights G hr cap) s.rho_pos).induce (shore (↑W : Set (V × Bool)) false)).finsetWalkLength
        s.length u v).card
  bipartite : ∀ W ∈ parts, Disjoint (W : Set (V × Bool)) (DoubleCover.flip ⁻¹' W) → ∀
    (u : shore (↑W : Set (V × Bool)) false) (v : shore (↑W : Set (V × Bool)) true),
    s.b*(Fintype.card V : ℝ)^(s.length-1) ≤ ((crossingGraph
      (WeightedWalks.heavyGraph (WeightedWalks.bundleWeights G hr cap) s.rho_pos)
      (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).finsetWalkLength
        s.length ⟨u.val,Or.inl u.property⟩ ⟨v.val,Or.inr v.property⟩).card

universe u v

theorem sparse_partition (M : ℕ) (mp : 0 < M) (ξ : ℝ → ℝ → ℕ → ℝ)
    (pos : ∀ b ρ L, 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → 3 ≤ L → Odd L → 0 < ξ b ρ L) :
    ∃ ε > (0:ℝ), ∃ scales : Fin (20*M) → WalkScale,
      ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E]
        (G : Multigraph V E) (r Δ : ℕ) (hr : 0 < r) (_hp : 0 < Δ) (cap : G.MultiplicityLE r),
        let d := (Δ : ℝ)/r
        let N := (M:ℝ)*d
        G.maxDegree ≤ Δ → (Fintype.card V : ℝ) ≤ N →
        (∑ v, ((Δ-G.degree v : ℕ) : ℝ)) ≤ ε*N*Δ →
        ∃ j, let s := scales j
          Nonempty (WideCorePartition G (Δ := Δ) hr cap s (ξ s.b s.ρ s.length*N)) := by
  classical
  obtain ⟨ε,εpos,scales,construct⟩ := wide_sheet.{u,v} M mp ξ (show 0 < 1/(M:ℝ) by positivity) pos
  refine ⟨ε,εpos,scales,?_⟩
  intro V E _ _ _ G r Δ hr hp cap d N degree order deficit
  obtain ⟨j,a,I,eqI,cells,D,ap,tol,ac,small,stable,del,swap,deg,walks⟩ :=
    construct V E G r Δ hr hp cap degree order deficit
  let _ := eqI
  let s := scales j
  let h := ξ s.b s.ρ s.length
  let K (z : V × Bool) := fiber cells (cells z) \ D
  let C := (univ \ D).image K
  let U := baseSide D false
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have dp : 0 < d := div_pos (by exact_mod_cast hp) rp
  have Np : 0 < N := by unfold N; positivity
  have kp : 0 < d-a*N := by
    have small' : a * M < 1/100 := by
      apply (lt_div_iff₀ (show (0:ℝ) < M by positivity)).mp
      convert ac using 1
      ring
    dsimp [N]
    nlinarith only [mul_lt_mul_of_pos_right small' dp,dp]
  have estimate : s.b*(Fintype.card V : ℝ)^(s.length-1) ≤ s.b*N^(s.length-1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) order _) s.acceptable.1.le
  have relax : d-h*N ≤ d-a*N := by linarith only [mul_lt_mul_of_pos_right tol Np]
  have mk (z x : V × Bool) : x ∈ K z ↔ cells x = cells z ∧ x ∉ D := by simp [K,fiber]
  have member (W : Finset (V × Bool)) : W ∈ C ↔ ∃ z ∉ D, K z = W := by simp [C]
  have own (W : Finset (V × Bool)) (hw : W ∈ C) (x : V × Bool) (hx : x ∈ W) :
      K x = W ∧ x ∉ D := by
    obtain ⟨z,_,rfl⟩ := (member W).mp hw
    obtain ⟨eq,hn⟩ := (mk z x).mp hx
    exact ⟨by simp [K,eq],hn⟩
  have bounds (W : Finset (V × Bool)) (hw : W ∈ C) (x : V × Bool) (hx : x ∈ W) :
      d-a*N ≤ (row (sheetWeight G) W x : ℝ)/r := by
    obtain ⟨eq,hn⟩ := own W hw x hx
    exact eq ▸ deg x hn
  have big (W : Finset (V × Bool)) (hw : W ∈ C) (b : Bool) : d-a*N ≤ (baseSide W b).card := by
    apply shore_large G W _ kp hr cap (bounds W hw) b
    obtain ⟨z,hz,rfl⟩ := (member W).mp hw
    exact ⟨z,(mk z z).mpr ⟨rfl,hz⟩⟩
  have Ucard : (U.card : ℝ) ≤ a*N/2 := by
    have e : U.card ≤ D.card := card_le_card_of_injOn (fun v : V => (v,false))
      (fun v hv => (mem_filter.mp hv).2) (fun _ _ _ _ eq => congrArg Prod.fst eq)
    exact (show (U.card : ℝ) ≤ D.card by exact_mod_cast e).trans del
  have outside (v : V) (hv : v ∈ U) (W : Finset (V × Bool)) (hw : W ∈ C) :
      v ∉ baseSide W false := fun hW => (own W hw (v,false) (mem_filter.mp hW).2).2 (mem_filter.mp hv).2
  refine ⟨j,⟨⟨U,C,?_,?_,outside,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · change (U.card : ℝ) ≤ h*N
    linarith only [Ucard, mul_lt_mul_of_pos_right tol Np, mul_pos ap Np]
  · intro v
    constructor
    · intro hv
      have alive : (v,false) ∉ D := fun hd => hv (mem_filter.mpr ⟨mem_univ _,hd⟩)
      exact ⟨K (v,false),⟨(member _).mpr ⟨(v,false),alive,rfl⟩,
        mem_filter.mpr ⟨mem_univ _,(mk _ _).mpr ⟨rfl,alive⟩⟩⟩,
        fun W ⟨hw,hW⟩ => (own W hw (v,false) (mem_filter.mp hW).2).1.symm⟩
    · rintro ⟨W,⟨hw,hW⟩,_⟩ hv
      exact outside v hv W hw hW
  · intro W hw
    obtain ⟨z,hz,rfl⟩ := (member W).mp hw
    refine (member _).mpr ⟨exchange z, fun hx => hz ((swap z).mp hx),?_⟩
    ext y
    rw [mk]
    have eq : exchange (exchange y) = y := exchange.left_inv y
    have stable' := stable (exchange y) z
    rw [eq] at stable'
    constructor
    · rintro ⟨h,alive⟩
      exact mem_map.mpr ⟨exchange y,(mk _ _).mpr ⟨stable'.mpr h,fun d => alive ((swap y).mp d)⟩,eq⟩
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨cx,alive⟩ := (mk _ _).mp hx
      exact ⟨(stable x z).mp cx,fun d => alive ((swap x).mp d)⟩
  · intro W hw
    obtain ⟨z,_,rfl⟩ := (member W).mp hw
    exact fixed_or_apart cells D stable swap (cells z)
  · intro W hw b
    exact ⟨relax.trans (big W hw b), by exact_mod_cast kp.trans_le (big W hw b)⟩
  · intro W hw b u hu
    have bound := (le_div_iff₀ rp).mp (relax.trans (bounds W hw (u,b) (mem_filter.mp hu).2))
    rw [row_eq_shore, Nat.cast_sum] at bound
    have degree : d*(r:ℝ) = Δ := div_mul_cancel₀ _ rp.ne'
    change (Δ:ℝ)-r*(h*N) ≤ _
    linarith only [show (d-h*N)*(r:ℝ) = Δ-r*h*N by rw [sub_mul,degree]; ring, bound]
  · intro W hw fixed
    obtain ⟨z,_,rfl⟩ := (member W).mp hw
    intro u v
    exact estimate.trans (fixed_walks _ fixed s.acceptable.2.2.2.2.2 (walks (cells z)) u v)
  · intro W hw apart
    obtain ⟨z,_,rfl⟩ := (member W).mp hw
    intro u v
    exact estimate.trans (crossing_walks _ apart (walks (cells z)) u v)

end Overfull.V64.WidePartition
