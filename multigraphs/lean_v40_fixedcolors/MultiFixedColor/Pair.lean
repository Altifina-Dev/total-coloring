import MultiFixedColor.PairBudget
import MultiFixedColor.PairFresh

/-!
# Vertex and unused-color slots for a bipartite core

The initial corrections account for the difference between the two
available supports. Every extra vertex slot creates an unused slot
of the same color on the opposite side. These extra unused slots
provide a large subfamily with at most eighteen occurrences per color.
-/

namespace MultiTotal.FixedColor

open Finset

variable {C : Type} [Fintype C]

structure SidePlan (d g m : ℕ) (t : ℝ) (F : Finset C) (L U : C → ℕ) : Prop where
  vertex : ∑ c, L c = m
  unused : ∑ c, U c = m
  avoid : ∀ c ∈ F, L c = 0
  vcap : ∀ c, L c ≤ 3*g
  ucap : ∀ c, U c ≤ 3*g
  many : ∃ T : C → ℕ, (∀ c, T c ≤ U c ∧ T c ≤ 18) ∧ t*d ≤ ((∑ c, T c : ℕ):ℝ)

structure PairedPlan (d g mA mB : ℕ) (t : ℝ) (s : C → ℤ) (F H : Finset C)
    (L R U V : C → ℕ) : Prop where
  left : SidePlan d g mA t F L U
  right : SidePlan d g mB t H R V
  apart : ∀ c, L c = 0 ∨ R c = 0
  balance : ∀ c, (L c:ℤ) + U c - R c - V c = -s c

private theorem complete (F : Finset C) (a x u v : C → ℕ) {d g m l n : ℕ} {t : ℝ}
    (gg : 18 ≤ g) (cap : ∀ c, a c ≤ 2*g) (old : ∑ c, x c = l)
    (sub : ∀ c, x c ≤ a c) (clear : ∀ c ∈ F, x c = 0)
    (fit : l ≤ m) (total : (∑ c, a c) - l + n = m)
    (extra : ∑ c, u c = m-l) (other : ∑ c, v c = n)
    (off : ∀ c ∈ F, u c = 0) (uc : ∀ c, u c ≤ 18) (vc : ∀ c, v c ≤ 18)
    (enough : t*d ≤ (n:ℝ)) :
    SidePlan d g m t F (fun c => x c + u c) (fun c => a c - x c + v c) := by
  constructor
  · rw [sum_add_distrib,old,extra,Nat.add_sub_of_le fit]
  · rw [sum_add_distrib,sum_tsub_distrib univ (fun c _ => sub c),old,other,total]
  · intro c hc
    rw [clear c hc,off c hc,add_zero]
  · intro c
    exact (Nat.add_le_add ((sub c).trans (cap c)) ((uc c).trans gg)).trans (by omega)
  · intro c
    exact (Nat.add_le_add ((Nat.sub_le _ _).trans (cap c)) ((vc c).trans gg)).trans (by omega)
  · exact ⟨v,fun c => ⟨Nat.le_add_left _ _,vc c⟩,by rw [other]; exact enough⟩

set_option maxHeartbeats 1500000 in
theorem paired (s : C → ℤ) (F H : Finset C) {d g mA mB : ℕ} {t η : ℝ}
    (card : Fintype.card C = d+2) (big : 1000 ≤ d) (gg : 18 ≤ g)
    (tp : 0 < t) (ts : t ≤ 1/40) (large : 100 ≤ t*d) (en : 0 ≤ η) (tiny : η ≤ t/10000)
    (sizeA : 7*t*d ≤ (mA:ℝ) ∧ (mA:ℝ) ≤ 1.06*d)
    (sizeB : 7*t*d ≤ (mB:ℝ) ∧ (mB:ℝ) ≤ 1.06*d)
    (diff : |(mA:ℝ)-mB| ≤ η*d)
    (signed : ∑ c, s c = -2*((mA:ℤ)-mB)) (cap : ∀ c, (s c).natAbs ≤ 2*g)
    (upper : Slots.half s ≤ 0.8*d)
    (shape : Slots.half s ≤ 1.5*max (mA:ℝ) mB ∨
      (0.52*d ≤ max (mA:ℝ) mB ∧ Slots.half s ≤ 0.55*d + 0.01*max (mA:ℝ) mB))
    (fA : (F.card:ℝ) ≤ η*d) (fB : (H.card:ℝ) ≤ η*d)
    (lower : F.Nonempty ∨ H.Nonempty → 5*(g:ℝ)*η*d ≤ Slots.half s) :
    ∃ L R U V : C → ℕ, PairedPlan d g mA mB t s F H L R U V := by
  obtain ⟨k,eq,tA,tB⟩ := Slots.Paired.totals s signed
  rw [eq] at upper shape lower
  let a c := (-s c).toNat
  let b c := (s c).toNat
  change (∑ c, a c) + mB = k + mA at tA
  change (∑ c, b c) + mA = k + mB at tB
  let lA := (∑ c, a c) / 2
  let lB := (∑ c, b c) - (∑ c, b c) / 2
  have sum : lA + lB = k := by unfold lA lB; omega
  have ba := Paired.budget F big gg tp ts large en tiny sizeA diff shape fA
    (fun h => lower (.inl h)) tA (l := lA) (by unfold lA; omega)
  have bb := Paired.budget H big gg tp ts large en tiny sizeB (by rw [abs_sub_comm]; exact diff)
    (by rw [max_comm (mB:ℝ) (mA:ℝ)]; exact shape) fB
    (fun h => lower (.inr h)) tB (l := lB) (by unfold lB; omega)
  have ca (c) : a c ≤ 2*g := by have := cap c; unfold a; omega
  have cb (c) : b c ≤ 2*g := by have := cap c; unfold b; omega
  obtain ⟨x,xt,xa,xf⟩ := Slots.Paired.designate a F ca ba.designate
  obtain ⟨y,yt,yb,yh⟩ := Slots.Paired.designate b H cb bb.designate
  have room := (Paired.space F H ts tiny upper fA fB).trans_eq card.symm
  obtain ⟨u,v,more⟩ := Paired.fresh F H x y (by rw [xt,yt,sum]) room ba.fill bb.fill
  have fa := ba.fit
  have fb := bb.fit
  have ta : (∑ c, a c) - lA + (mB-lB) = mA := by omega
  have tb : (∑ c, b c) - lB + (mA-lA) = mB := by omega
  refine ⟨fun c => x c + u c,fun c => y c + v c,
    fun c => a c - x c + v c,fun c => b c - y c + u c,
    complete F a x u v gg ca xt xa xf fa ta more.left more.right
      (fun c hc => (more.avoid c (.inr (.inl hc))).1) more.capA more.capB bb.many,
    complete H b y v u gg cb yt yb yh fb tb more.right more.left
      (fun c hc => (more.avoid c (.inr (.inr hc))).2) more.capB more.capA ba.many,?_,?_⟩
  · intro c
    by_cases old : 0 < x c + y c
    · obtain ⟨hu,hv⟩ := more.avoid c (.inl old)
      have hx := xa c
      have hy := yb c
      unfold a at hx
      unfold b at hy
      omega
    · have := more.apart c
      omega
  · intro c
    have hx := xa c
    have hy := yb c
    unfold a b at *
    omega

end MultiTotal.FixedColor
