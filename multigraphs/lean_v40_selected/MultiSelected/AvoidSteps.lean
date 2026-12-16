import MultiSelected.Avoid

/-!
# Entry into visited vertices

A matching step from an unvisited vertex cannot reach the visited set
along an old name. Only a shortcut in a single paired core remains.
For a reserve jump we use one neighborhood test and one paired-core test.
-/

namespace MultiTotal.Walk

open Finset Matrix
open scoped Classical
noncomputable section

private theorem avoid_sum {X : Type} [DecidableEq X] (U W : Finset X)
    (f : X → ℝ) {a p : ℝ} (pp : 0 ≤ p) (few : ((W ∩ U).card : ℝ) ≤ a)
    (support : ∀ y ∈ U, 0 < f y → y ∈ W ∧ f y ≤ p) :
    ∑ y ∈ U, f y ≤ a*p := by
  calc
    _ ≤ ∑ y ∈ U, if y ∈ W then p else 0 := by
      refine sum_le_sum fun y hy => ?_
      rcases lt_or_ge 0 (f y) with pos | no
      · obtain ⟨hit, le⟩ := support y hy pos
        rwa [ite_eq_left hit]
      · split
        · exact no.trans pp
        · exact no
    _ ≤ a*p := by
      rw [sum_ite_mem, inter_comm, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right few pp

variable {V E I : Type} [DecidableEq V] {A B : I → Finset V} {S : Finset V}

private theorem core_sum (z : Zones A B S) (U : Finset V) (x : V)
    (f : V → ℝ) {a p : ℝ} (ap : 0 ≤ a) (pp : 0 ≤ p)
    (few : ∀ i, (((A i ∪ B i) ∩ U).card : ℝ) ≤ a)
    (support : ∀ y ∈ U, 0 < f y → f y ≤ p ∧
      ∃ i, x ∈ A i ∪ B i ∧ y ∈ A i ∪ B i) :
    ∑ y ∈ U, f y ≤ a*p := by
  by_cases live : x ∈ S
  · refine (sum_nonpos fun y hy => ?_).trans (mul_nonneg ap pp)
    by_contra! pos
    obtain ⟨_,i,hx,_⟩ := support y hy pos
    exact z.out x live i hx
  obtain ⟨i,hi⟩ := z.cover x live
  refine avoid_sum U _ f pp (few i) ?_
  intro y hy pos
  obtain ⟨le,k,hx,hit⟩ := support y hy pos
  have eq : k = i := by
    by_contra ne
    exact disjoint_left.mp (z.dis k i ne) hx hi
  exact ⟨eq ▸ hit,le⟩

variable [Fintype E] {G : Graph V E} {W : Finset (Finset V)}

theorem AvoidTests.core_le (tests : AvoidTests G A B W) {a : ℝ} {Y : Finset V}
    (few : ∀ Z ∈ W, ((Z ∩ Y).card : ℝ) ≤ a) (i : I) :
    (((A i ∪ B i) ∩ Y).card : ℝ) ≤ a := by
  obtain ⟨Z,hZ,sub⟩ := tests.parts i
  exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter sub (Subset.refl _)))).trans (few Z hZ)

variable [Fintype V] [Fintype I] [DecidableEq E] {R U : Finset E}
    {D : V → ℝ} {d N γ η u t l a : ℝ} (p : ReserveData G R D A B S d N γ η u t l)
    (tests : AvoidTests G A B W) {Z : Finset V} (ap : 0 ≤ a)
    (few : ∀ Y ∈ W, ((Y ∩ Z).card : ℝ) ≤ a)

include p tests ap few

theorem ReserveData.avoid_first (hm : G.Matching U)
    (occ : ∀ i, Occupied G U (A i) (B i) η d)
    (closed : ∀ e ∈ U, G.a e ∈ Z ↔ G.b e ∈ Z)
    (x : V) (out : x ∉ Z) :
    ∑ y ∈ Z, matchMatrix G U A B x y ≤ 2*a*(3/d) := by
  have dp := p.scale.dp
  rw [mul_comm 2 a, mul_assoc a]
  refine core_sum p.zones Z x _ ap (by positivity) (tests.core_le few) ?_
  intro y hy pos
  rcases match_support G U A B hm x y pos with ⟨e,⟨he,hb⟩,_⟩ | ⟨fx,fy,i,cross⟩
  · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at hb
    obtain ⟨ne,ax,ay⟩ := hb
    have eq := closed e he
    unfold Graph.Inc at ax ay
    grind
  refine ⟨?_,i,mem_union.mpr (cross.imp And.left And.left),
    mem_union.mpr (cross.symm.imp And.right And.right)⟩
  have lower := (free_pair p.scale (p.pairs i) hm (occ i)).1
  have val : matchMatrix G U A B x y =
      1 / max (∑ z ∈ A i, freeMass G U z) (∑ z ∈ B i, freeMass G U z) := by
    rcases cross with ⟨left,right⟩ | ⟨right,left⟩
    · exact match_cross G U A B hm p.zones.dis left right fx fy
    have sym := congrArg (fun M : Matrix V V ℝ => M y x) (p.matching hm occ).kernel.sym
    change matchMatrix G U A B x y = matchMatrix G U A B y x at sym
    exact sym.trans (match_cross G U A B hm p.zones.dis left right fy fx)
  rw [val, ← mul_div_assoc, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) lower) dp]
  linarith only [dp,lower]

theorem ReserveData.avoid_jump (F : Finset E) (x : V) :
    ∑ y ∈ Z, (actual G (R \ F) u + short A B (remain (actual G R u))) x y ≤
      2*a*(100/(γ*d)) := by
  let K := short A B (remain (actual G R u))
  have gp := p.scale.gp
  have dp := p.scale.dp
  have pp : 0 ≤ 100/(γ*d) := by positivity
  have real : ∑ y ∈ Z, actual G (R \ F) u x y ≤ a*(100/(γ*d)) := by
    obtain ⟨Y,hY,cover⟩ := tests.neighbors x
    refine avoid_sum Z Y _ pp (few Y hY) ?_
    intro y _ pos
    have ne : ((R \ F) ∩ G.bundle x y).Nonempty := by
      by_contra fail
      rw [actual_apply,not_nonempty_iff_eq_empty.mp fail,card_empty,Nat.cast_zero,zero_div] at pos
      exact lt_irrefl _ pos
    obtain ⟨e,he⟩ := ne
    have kn : 0 ≤ K x y :=
      short_nonneg _ _ _ (fun v => sub_nonneg.mpr (p.kbase.row v)) x y
    exact ⟨cover y e (mem_inter.mp he).2,
      (actual_mono G p.scale.up.le sdiff_subset x y).trans
        ((le_add_of_nonneg_right kn).trans (p.cap x y))⟩
  have extra : ∑ y ∈ Z, K x y ≤ a*(100/(γ*d)) := by
    refine core_sum p.zones Z x _ ap pp (tests.core_le few) ?_
    intro y _ pos
    obtain ⟨i,cross⟩ := short_support A B _ pos.ne'
    exact ⟨(le_add_of_nonneg_left (p.kbase.nn x y)).trans (p.cap x y),
      i,mem_union.mpr (cross.imp And.left And.left),
      mem_union.mpr (cross.symm.imp And.right And.right)⟩
  simp only [Matrix.add_apply, sum_add_distrib]
  exact (add_le_add real extra).trans_eq (by ring)

end
end MultiTotal.Walk
