import MultiFixedColor.BipScale
import MultiFixedColor.BipLabels
import MultiType.ShortPairs

/-! The bipartite case at an untested core. The two sets of
designations use the correction mass bound appropriate to the
core. Cancelled designations are placed on a matching of nonedges. -/

namespace MultiTotal.FixedColor

open Finset Slots Typed
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [DecidableEq C] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {R : Finset E}
    {N d : ℕ} {a q b ρ t : ℝ} {bad : V → Finset C}

set_option maxHeartbeats 2500000 in
theorem bipartite (P : (G.spanning R).Painting C) (A B : Finset V) (apart : Disjoint A B)
    (sc : Small N a q b ρ) (sz : Size N d b ρ)
    (card : Fintype.card C = d+2)
    (left : FixedColor.Side P A bad N d a q t) (right : FixedColor.Side P B bad N d a q t)
    (insideA : ∀ x ∈ A, ((A.filter (G.underlying.Adj x)).card:ℝ) ≤ a*d)
    (insideB : ∀ x ∈ B, ((B.filter (G.underlying.Adj x)).card:ℝ) ≤ a*d)
    (diff : |(A.card:ℝ)-B.card| ≤ t/100*d)
    (gap : ρ/3*d^2 < ((G.gaps A B).card:ℝ))
    (signed : ∑ c, P.offset A B ((A.card:ℤ)-B.card) c = -2*((A.card:ℤ)-B.card))
    (point : ∀ c, (P.offset A B ((A.card:ℤ)-B.card) c).natAbs ≤ cap N)
    (shape : half (P.offset A B ((A.card:ℤ)-B.card)) ≤ 1.5*max (A.card:ℝ) B.card ∨
      (0.52*d ≤ max (A.card:ℝ) B.card ∧
        half (P.offset A B ((A.card:ℤ)-B.card)) ≤ 0.55*d + 0.01*max (A.card:ℝ) B.card))
    (tp : 0 < t) (ts : t ≤ 1/40) (rho : ρ ≤ t/100)
    (tiny : 10^6*((N:ℝ)+5)^2*(cap N:ℝ)*a ≤ ρ*t)
    (fee : q ≤ t/10) (tail : limit N b ≤ t*d/10) :
    ∃ f u : V → C, (∀ x ∈ A ∪ B, f x ∉ bad x) ∧
      (∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, G.underlying.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ A ∪ B, ¬P.hit (u x) x ∧ f x ≠ u x) ∧
      (∀ c, (A.filter fun x => c ∈ palette P f u x).card =
        (B.filter fun x => c ∈ palette P f u x).card) ∧
      ∀ S ∈ ({A,B} : Finset (Finset V)), ∀ c, (loss P S f u c:ℝ) ≤ q*d + limit N b := by
  let _ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 1000) sz.big
  have dn := Nat.cast_nonneg (α := ℝ) d
  have large : 100 ≤ t*d := by
    linarith only [mul_le_mul_of_nonneg_right rho dn,sz.large]
  obtain ⟨X,Y,k,sel⟩ := designate _ (FixedColor.trouble A bad d (t/4))
    (FixedColor.trouble B bad d (t/4)) signed point
  obtain ⟨bound,cost,small⟩ := Bip.price sc sz sel
    (left.few dp sc.positive.le (by positivity)) (right.few dp sc.positive.le (by positivity))
    left.upper right.upper tp rho tiny
  have many : k*(A.card+B.card) < (G.gaps A B).card := by exact_mod_cast cost.trans_lt gap
  obtain ⟨l,r,nonedge⟩ := paired_pairs G A B apart many
  obtain ⟨fa,fb⟩ := Bip.fit sel left.lower right.lower diff shape bound ts large
  obtain ⟨room,space,fill⟩ := placement sc sz (t := k)
    (by linarith only [bound,mul_le_mul_of_nonneg_right ts dn,dn]) card
  let D := ⌈25*t*d⌉₊
  let α := a*d/(D:ℝ)
  have lo : 25*t*d ≤ (D:ℝ) := Nat.le_ceil _
  have hi : (D:ℝ) < 25*t*d + 1 := Nat.ceil_lt_add_one (by positivity)
  have pos : 0 < (D:ℝ) := by linarith only [lo,large]
  have scale : α*D = a*d := div_mul_cancel₀ _ pos.ne'
  have an : 0 ≤ α := div_nonneg (mul_nonneg sc.positive.le dn) pos.le
  have la := Bip.input left insideA sel.avoidA fa small large (Nat.le_add_right A.card B.card)
    lo hi scale
  have lb := Bip.input right insideB sel.avoidB fb small large (Nat.le_add_left B.card A.card)
    lo hi scale
  obtain ⟨f,W,u,v,labels⟩ := Bip.labels G.underlying bad A B sel point la lb
    left.upper right.upper apart l r nonedge card an
    (by rw [mul_assoc (4:ℝ) α,scale,← mul_assoc]; exact room) space
    (by rw [mul_assoc (2:ℝ) α,scale,← mul_assoc]; exact fill)
  have free (x) (hx : x ∈ A ∪ B) : ¬P.hit (f x) x := by
    intro hit
    apply labels.allowed x hx
    exact (mem_union.mp hx).elim (fun ha => left.covers x ha _ hit)
      (fun hb => right.covers x hb _ hit)
  have deg (x) (hx : x ∈ A ∪ B) : ((G.star R x).card:ℝ) ≤ a*d :=
    (mem_union.mp hx).elim (left.degree x) (right.degree x)
  obtain ⟨w,ok,same,count⟩ := Bip.apply_unused P sc sz sel point labels apart free deg
    left.column right.column fa fb large fee tail
  exact ⟨f,w,labels.allowed,labels.proper,ok,same,count⟩

end
end MultiTotal.FixedColor
