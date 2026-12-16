import MultiSwitch.Costs

/-! Side tests used for the exchanges. The two directed counts
concern the same exceptional names at a given padding graph. -/

namespace MultiTotal.Switch

open Finset Stage Restore TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq V]

structure Pads (G : Graph V E) (D : Finset E) (R : Finset V)
    (L Z : I → Finset V) (B : I → Finset E) (β : I → ℝ)
    (T : Finset (Request V E)) (H : Finset (Finset V)) (d N : ℕ) : Prop where
  left : ∀ i, L i ⊆ R
  right : ∀ i, Z i ⊆ R
  sepL : Pairwise fun i j => Disjoint (L i) (L j)
  sepZ : Pairwise fun i j => Disjoint (Z i) (Z j)
  sep : ∀ i j, Disjoint (L i) (Z j)
  size : ∀ i, 900*N*d ≤ (Z i).card
  high : ∀ i, (L i).card ≤ 2002*N*d
  order : ∀ i, (Z i).card ≤ (L i).card
  offset : ∀ i, ((L i).card:ℝ)-(Z i).card ≤ β i*d+2
  nonneg : ∀ i, 0 ≤ β i
  small : ∀ i, β i ≤ 1
  cross : ∀ i, Opposite G D (B i) (L i) (Z i)
  volume : ∀ i, ((∑ x ∈ L i ∪ Z i, (G.star (B i) x).card:ℕ):ℝ) ≤ β i*(d:ℝ)^2+d
  testL : ∀ i, L i ∈ H
  testZ : ∀ i, Z i ∈ H
  hitL : ∀ i, recv D (L i) ∈ T
  hitZ : ∀ i, recv D (Z i) ∈ T
  out : ∀ i, ⟨L i ∪ Z i,B i,true⟩ ∈ T
  into : ∀ i, ⟨L i ∪ Z i,B i,false⟩ ∈ T

structure Bounds (N d q μ : ℕ) (γ : ℝ) : Prop where
  dp : 0 < d
  np : 8 ≤ N
  qd : q ≤ d
  gp : 0 < γ
  gl : γ ≤ 1
  area : 8 ≤ (N:ℝ)*γ
  lg : 1 ≤ Real.log d
  small : 2002*(N:ℝ)*d*Restore.rate d N q μ γ + err d ≤ (d:ℝ)/(Real.log d)^5

variable [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {A D : Finset E} {R : Finset V} {L Z : I → Finset V} {B : I → Finset E}
    {β : I → ℝ} {T : Finset (Request V E)} {H : Finset (Finset V)}
    {Q : V → Finset E} {m : V → ℕ} {d N q μ : ℕ} {γ : ℝ}

theorem Pads.estimates (p : Pads G D R L Z B β T H d N)
    (a : Chosen G A D R T m Q d N q μ γ) (sc : Bounds N d q μ γ)
    (miss : ∀ Y ∈ H, Y ⊆ R →
      |(∑ x ∈ Y, (m x:ℝ)) - q*((Y.card:ℝ)/((N*d:ℕ):ℝ))| ≤ 17*err d) (i : I) :
    deficits G Q (L i) ≤ d ∧ deficits G Q (Z i) ≤ d ∧
      |(deficits G Q (L i):ℝ) - deficits G Q (Z i)| ≤ unmatched d q γ (β i) :=
  ⟨total_le a (p.left i) (p.hitL i) (p.high i) sc.gp sc.small sc.lg,
   total_le a (p.right i) (p.hitZ i) ((p.order i).trans (p.high i)) sc.gp sc.small sc.lg,
   difference a sc.dp sc.np sc.qd (p.nonneg i) (p.small i) sc.gp sc.gl (p.order i)
     (p.offset i) (p.cross i) (p.out i) (p.into i) (p.volume i)
     (miss _ (p.testL i) (p.left i)) (miss _ (p.testZ i) (p.right i))⟩

theorem sub_total (x y : ℕ) : (((x-y)+(y-x):ℕ):ℝ) = |(x:ℝ)-y| := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]


end
end MultiTotal.Switch
