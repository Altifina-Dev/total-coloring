import MultiFixedColor.ShortSide
import MultiFixedColor.ShortChoice
import MultiFixedColor.ShortScale
import MultiType.Cycle
import MultiType.Large
import MultiType.ShortPairs

/-! Assign vertex and unused colors in an ordinary core of type
j. Below the palette size the given bound on odd columns replaces
the order estimate for multiplicity two. The large case uses the
same sparse-set hypothesis as before. -/

namespace MultiTotal.FixedColor

open Finset Slots TotalColoring.Extraction TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E C I : Type} [Fintype V] [Fintype E] [Fintype C] [DecidableEq C]
    {G : Graph V E} [DecidableRel G.underlying.Adj]
    {N d : ℕ} {a q b ρ t : ℝ} {S : Finset V} {bad : V → Finset C}

set_option maxHeartbeats 1000000 in
theorem ordinary_labels {R : Finset E} {P : (G.spanning R).Painting C}
    (sc : Typed.Small N a q b ρ) (sz : Typed.Size N d b ρ)
    (card : Fintype.card C = d+2) (reg : ∀ x, G.deg x = d)
    (side : Side P S bad N d a q t)
    (tp : 0 < t) (ts : t ≤ 1/40) (rho : ρ ≤ t/100)
    (tiny : 10000*((N:ℝ)+5)*a ≤ ρ*t)
    (extra : S.card < d+2 →
      ((Ordinary.columns S.card (P.coverage S)).card:ℝ) ≤ 1.5*S.card ∨
      0.52*d ≤ (S.card:ℝ))
    (gap : S.card < d+2 → 2*ρ*d^2 < ((G.gaps S S).card:ℝ))
    (sparse : ∀ U : Finset V, U ⊆ S → U.card ≤ d →
      ∑ x ∈ U, degreeTo G.underlying U x ≤ (1-50*b)*d*U.card) :
    ∃ f : V → C, (∀ x ∈ S, f x ∉ bad x) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.underlying.Adj x y → f x ≠ f y) ∧
      (∀ c, ((S.filter fun x => f x = c).card:ℝ) ≤ Typed.uses N b) ∧
      (Ordinary.columns S.card (fun c => P.coverage S c +
        (S.filter fun x => f x = c).card)).card ≤ S.card := by
  have big := sz.big
  by_cases small : S.card < d+2
  · have few := side.few (by omega) sc.positive.le tp
    have cols := (card_le_univ (Ordinary.columns S.card (P.coverage S))).trans_eq card
    obtain ⟨cost,price,enough,room,_,_⟩ :=
      short_floor sc sz side.lower small cols tp ts rho tiny (extra small)
    let p := ⌊ρ*d/5⌋₊
    have many : 4*p*S.card < (G.gaps S S).card := by exact_mod_cast cost.trans_lt (gap small)
    obtain ⟨M,eq,inside⟩ := ordinary_pairs G S many
    obtain ⟨f,ok,good,twice,odd⟩ := short G.underlying S bad (P.coverage S) M
      (trouble S bad d t) (b := 4*a*d) (u := t*d) inside (by rwa [card])
      (by rw [eq]; exact enough) (by rw [eq]; exact Nat.cast_le.mp (few.trans price))
      (fun _ hc => rare hc) (fun x hx => by linarith only [side.row x hx])
      (by rw [eq]; exact room)
    refine ⟨f,ok,good,fun c => ?_,odd⟩
    exact le_trans (by exact_mod_cast twice c) (Typed.enough N b sz.bp sz.bs).1
  obtain ⟨f,ok,good,cnt⟩ := Typed.large G.underlying S bad card
    (by linarith only [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ (N:ℝ)+2) sz.bp sz.bs (by omega)
    (by omega) side.upper sz.high sz.grow sparse sc.save sc.positive.le side.row
    (fun x => (G.degree_underlying_le x).trans_eq (reg x))
  exact ⟨f,ok,good,cnt,(card_le_univ _).trans (by omega)⟩

set_option maxHeartbeats 1500000 in
theorem ordinary (H : Parts I V) (P : (G.spanning (G.keptEdges H)).Painting C)
    (i : I) (fixed : H.opposite i = i)
    (sc : Typed.Small N a q b ρ) (sz : Typed.Size N d b ρ)
    (card : Fintype.card C = d+2) (reg : ∀ x, G.deg x = d)
    (side : Side P (H.part i) bad N d a q t)
    (tp : 0 < t) (ts : t ≤ 1/40) (rho : ρ ≤ t/100)
    (tiny : 10000*((N:ℝ)+5)*a ≤ ρ*t)
    (fee : q ≤ t/10) (tail : Typed.limit N b ≤ t*d/10)
    (extra : (H.part i).card < d+2 →
      ((Ordinary.columns (H.part i).card (P.coverage (H.part i))).card:ℝ) ≤ 1.5*(H.part i).card ∨
      0.52*d ≤ ((H.part i).card:ℝ))
    (gap : (H.part i).card < d+2 → 2*ρ*d^2 < ((G.gaps (H.part i) (H.part i)).card:ℝ))
    (sparse : ∀ U : Finset V, U ⊆ H.part i → U.card ≤ d →
      ∑ x ∈ U, degreeTo G.underlying U x ≤ (1-50*b)*d*U.card) :
    ∃ f u : V → C, (∀ x ∈ H.part i, f x ∉ bad x) ∧
      (∀ x ∈ H.part i, ∀ y ∈ H.part i, G.underlying.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ H.part i, ¬P.hit (u x) x ∧ f x ≠ u x) ∧
      (∀ c, Even ((H.part i).filter fun x => c ∈ palette P f u x).card) ∧
      ∀ c, (Typed.loss P (H.part i) f u c:ℝ) ≤ q*d + Typed.limit N b := by
  obtain ⟨f,ok,proper,count,odd⟩ :=
    ordinary_labels sc sz card reg side tp ts rho tiny extra gap sparse
  have free (x) (hx : x ∈ H.part i) : ¬P.hit (f x) x := fun hit =>
    ok x hx (side.covers x hx _ hit)
  let _ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have size : (H.part i).card ≤ (N+2)*Fintype.card C := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (show d ≤ Fintype.card C by omega))
    exact_mod_cast side.upper
  obtain ⟨U,total,capU,even⟩ := Ordinary.cycle_plan _ _ size odd
    (ordinary_total G H P reg card i fixed f free)
  have col (c : C) : (P.coverage (H.part i) c:ℝ) +
      ((H.part i).filter fun x => f x = c).card ≤ q*d + Typed.uses N b :=
    add_le_add (side.column c) (count c)
  obtain ⟨u,valid,cnt⟩ := assign_unused P (H.part i) f U (k := N+5) total side.degree col
    ⟨U,fun _ => le_rfl,capU,by
      rw [← Nat.cast_sum,total,Nat.cast_add,Nat.cast_ofNat]
      exact (short_unused sz tp tiny fee tail).trans side.lower⟩
  refine ⟨f,u,ok,proper,valid,fun c => ?_,fun c => ?_⟩
  · have bd := support_bound P (H.part i) f u free valid c
    rw [support_palette P _ _ _ free valid,cnt,Nat.sub_add_eq]
    rw [cnt] at bd
    exact even c (by omega)
  · have ub := (Nat.cast_le (α := ℝ)).mpr (capU c)
    unfold Typed.loss
    rw [cnt,Nat.cast_add,Nat.cast_add]
    push_cast at ub
    linarith only [col c,ub,(Typed.enough N b sz.bp sz.bs).2.1]

end
end MultiTotal.FixedColor
