import MultiMain.HelperRows
import MultiMain.StageExchange

/-! Simultaneous exchanges on the support of the available virtual
names. Each helper keeps one specific name to erase. The new pairs
avoid the entire forbidden graph, including all earlier matchings. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E K I : Type} {L Z : K → Finset V} {F : SimpleGraph V}

private theorem new_pair {r s : I → V}
    (loc : ∀ i, ∃ k, r i ∈ L k ∧ s i ∈ Z k) (fresh : ∀ i, ¬ F.Adj (r i) (s i))
    {a b : V} (ab : link r s a b) :
    ¬ F.Adj a b ∧ ∃ k, (a ∈ L k ∧ b ∈ Z k) ∨ (b ∈ L k ∧ a ∈ Z k) := by
  refine ⟨ab.fresh fresh, ?_⟩
  obtain ⟨i, h⟩ := ab
  obtain ⟨k, hk⟩ := loc i
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨k, Or.inl hk⟩
  · exact ⟨k, Or.inr hk⟩

theorem switch_names [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype K]
    (G : Graph V E) (C T : Finset E) (Q : V → Finset E) (F : SimpleGraph V)
    [DecidableRel F.Adj] (L Z : K → Finset V) (q : V → ℕ) (U : K → Finset (V × V))
    {d : ℕ} (usable : T ⊆ C) (sub : G.view C ≤ F)
    (deficit : ∀ z, q z = (incoming G Q z \ Q z).card)
    (sepL : Pairwise fun i j => Disjoint (L i) (L j))
    (sepZ : Pairwise fun i j => Disjoint (Z i) (Z j))
    (sep : ∀ i j, Disjoint (L i) (Z j))
    (left : ∀ i x, ((U i).filter fun e => e.1 = x).card ≤ d)
    (right : ∀ i y, ((U i).filter fun e => e.2 = y).card ≤ d)
    (loc : ∀ i e, e ∈ U i → e.1 ∈ L i ∧ e.2 ∈ Z i ∧ (G.view T).Adj e.1 e.2)
    (low : ∀ z, F.degree z ≤ 2 * d)
    (big : ∀ i, (2 * (∑ z ∈ L i, q z) + 2 * (∑ z ∈ Z i, q z) + 4 * d) * d < (U i).card) :
    ∃ (A : Finset E) (H : SimpleGraph V) (_ : DecidableRel H.Adj) (r : V → ℕ),
      A ⊆ T ∧ Exchange G C Q A (simpleNames H) r ∧
      (∀ a b, H.Adj a b → ¬ F.Adj a b ∧
        ∃ i, (a ∈ L i ∧ b ∈ Z i) ∨ (b ∈ L i ∧ a ∈ Z i)) ∧
      (∀ z, r z ≤ q z) ∧
      ∀ i, (∑ z ∈ L i, r z) = (∑ z ∈ L i, q z) - (∑ z ∈ Z i, q z) ∧
        (∑ z ∈ Z i, r z) = (∑ z ∈ Z i, q z) - (∑ z ∈ L i, q z) := by
  choose I inst x y u v ok iu iv cap remL remZ using fun i =>
    choose_block (L i) (Z i) q (U i) F (left i) (right i)
      (fun e h => ⟨(loc i e h).1, (loc i e h).2.1⟩) low (big i)
  let _ : ∀ i, Fintype (I i) := inst
  have xl (i j) : x i j ∈ L i := (ok i j).1
  have yz (i j) : y i j ∈ Z i := (ok i j).2.1
  have helper (i j) : u i j ∈ L i ∧ v i j ∈ Z i ∧ (G.view T).Adj (u i j) (v i j) :=
    loc i _ (ok i j).2.2.1
  have ul (i j) := (helper i j).1
  have vz (i j) := (helper i j).2.1
  let X := Blocks.join x
  let Y := Blocks.join y
  let U := Blocks.join u
  let W := Blocks.join v
  have distinct (i j : Σ l, I l) : U i ≠ W j := by
    intro eq
    exact disjoint_left.mp (sep i.1 j.1) (show U i ∈ L i.1 from ul i.1 i.2)
      (eq.symm ▸ (show W j ∈ Z j.1 from vz j.1 j.2))
  have facts (i : Σ l, I l) : 0 < q (X i) ∧ 0 < q (Y i) ∧ q (U i) = 0 ∧ q (W i) = 0 ∧
      ¬ F.Adj (X i) (W i) ∧ ¬ F.Adj (U i) (Y i) := (ok i.1 i.2).2.2.2
  have away (i j : Σ l, I l) : U i ≠ X j ∧ U i ≠ Y j ∧ W i ≠ X j ∧ W i ≠ Y j := by
    have ne {a b : V} (ha : q a = 0) (hb : 0 < q b) : a ≠ b :=
      fun eq => hb.ne' (eq ▸ ha)
    obtain ⟨_, _, hu, hw, _⟩ := facts i
    obtain ⟨hx, hy, _⟩ := facts j
    exact ⟨ne hu hx, ne hu hy, ne hw hx, ne hw hy⟩
  obtain ⟨total, eqL, eqZ⟩ := Blocks.totals sepL sepZ sep xl yz q cap
  have uu : Function.Injective U := Blocks.injective sepL ul iu
  have ww : Function.Injective W := Blocks.injective sepZ vz iv
  obtain ⟨A,okA,matching,degree⟩ := take_helpers G distinct uu ww
    (T := T) (fun i => (helper i.1 i.2).2.2)
  let H := swapGraph ⊥ X Y U W
  have safe (a b) (ab : H.Adj a b) : ¬ F.Adj a b ∧
      ∃ i, (a ∈ L i ∧ b ∈ Z i) ∨ (b ∈ L i ∧ a ∈ Z i) := by
    rcases ab.2 with e | e | e
    · exact False.elim e.1
    · refine new_pair ?_ (fun i => (facts i).2.2.2.2.1) e
      exact fun i => ⟨i.1,xl i.1 i.2,vz i.1 i.2⟩
    · refine new_pair ?_ (fun i => (facts i).2.2.2.2.2) e
      exact fun i => ⟨i.1,ul i.1 i.2,yz i.1 i.2⟩
  let r (z : V) := q z - (demand X z + demand Y z)
  refine ⟨A,H,inferInstance,r,okA,⟨okA.trans usable,matching,simpleNames_mu H,?_,?_⟩,
    safe,fun z => Nat.sub_le _ _,?_⟩
  · intro e
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    simp only [bundle,mem_filter,mem_univ,true_and] at hw
    obtain ⟨ne,first,second⟩ := hw
    apply (safe _ _ (simpleNames_adj H e)).1
    apply sub
    refine ⟨w.val,w.property,?_⟩
    change G.Inc _ w.val at first second
    unfold Inc at first second
    unfold Joins
    grind
  · intro z
    rw [degree,← deficit,inserted_degree X Y U W distinct uu ww away]
    have bound := total z
    change demand X z + demand Y z ≤ q z at bound
    unfold r
    omega
  · intro i
    constructor
    · refine (sum_congr rfl ?_).trans (remL i)
      exact fun z hz => congrArg (q z - ·) (eqL i z hz)
    · refine (sum_congr rfl ?_).trans (remZ i)
      exact fun z hz => congrArg (q z - ·) (eqZ i z hz)

end
end MultiTotal.Stage
