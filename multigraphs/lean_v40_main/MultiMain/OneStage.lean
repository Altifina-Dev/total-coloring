import MultiMain.StageChoices
import MultiMain.Pads
import MultiMain.NextState
import MultiMain.NextFactor

/-! A full nonfinal stage. The same named matchings determine the
erasures, the imbalance estimate and the regular successor. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open scoped Classical
noncomputable section

structure Schedule (d N j p : ℕ) (θ γ β : ℝ) : Prop where
  plan : Plan d j N p β γ
  choose : EraseAll d N p j γ
  scale : CandidateScale d N j γ
  room : Room d θ γ
  area : 8 ≤ (N:ℝ)*γ
  np : 2 ≤ N
  gl : γ ≤ 1

theorem schedule (N p : ℕ) (np : 2 ≤ N) (θ γ β : ℝ)
    (tp : 0 < θ) (gp : 0 < γ) (gl : γ ≤ 1) (area : 8 ≤ (N:ℝ)*γ)
    (bp : 0 < β) (bs : β ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ j, Schedule d N j p θ γ β := by
  have pos : 0 < N := by omega
  obtain ⟨A,pa⟩ := plan p N pos β γ bp bs gp
  obtain ⟨B,pb⟩ := choose_erasures N p pos γ gp
  obtain ⟨C,pc⟩ := candidate_scale N pos gp
  obtain ⟨E,pe⟩ := room θ γ tp gp
  refine ⟨max (max A B) (max C E),?_⟩
  intro d hd
  obtain ⟨ab,ce⟩ := max_le_iff.mp hd
  obtain ⟨ha,hb⟩ := max_le_iff.mp ab
  obtain ⟨hc,he⟩ := max_le_iff.mp ce
  obtain ⟨j,P⟩ := pa d ha
  exact ⟨j,P,pb d hb j P.w,pc d hc j P.w,pe d he,area,np,gl⟩

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {D : Finset E} {T : Finset (Finset V)} {L Z : I → Finset V}
    {B : I → Finset E} {c : I → V → ℕ} {a : I → ℝ}
    {F : SimpleGraph V} [DecidableRel F.Adj] {d N j p l t r : ℕ} [NeZero d] {θ γ β : ℝ}

def whole {Y : Type} (L Z : I → Finset Y) (i : I) := L i ∪ Z i

structure Step (G : Graph V E) (D : Finset E) (F : SimpleGraph V) (T : Finset (Finset V))
    (L Z : I → Finset V) (a : I → ℝ) (d N j t : ℕ) (γ : ℝ)
    (M : Fin (2^j) → Finset E) (Q : V → Finset E) (K : Finset E)
    (J : SimpleGraph V) [DecidableRel J.Adj] (q : V → ℕ) : Prop where
  pick : Picked G univ T d N j t (2^j) γ M
  erase : Erasure G (univ \ univ.biUnion M) D (Round.missed G M) d Q
  exchange : Exchange G (erasedSet (univ \ univ.biUnion M) Q) Q K (simpleNames J) q
  orig : K ⊆ D
  safe : ∀ x y, J.Adj x y → ¬ F.Adj x y ∧
    ∃ i, (x ∈ L i ∧ y ∈ Z i) ∨ (y ∈ L i ∧ x ∈ Z i)
  incoming_bound : ∀ U ∈ T, (∑ y ∈ U, ((incoming G Q y).card : ℝ)) ≤
    pointRate d N (2^j) γ * U.card + err d
  extra : ∀ x, q x ≤ (incoming G Q x \ Q x).card
  sides : ∀ i, (∑ x ∈ L i, q x) = deficits G Q (L i) - deficits G Q (Z i) ∧
    (∑ x ∈ Z i, q x) = deficits G Q (Z i) - deficits G Q (L i)
  imbalance : ∀ i, |(deficits G Q (L i) : ℝ) - deficits G Q (Z i)| ≤
    sideError d N (2^j) (a i) γ
  edits : let R := univ \ univ.biUnion M
    ∀ x, ((G.star (R \ (erasedSet R Q \ K)) x).card:ℝ) +
      (simpleNames J).deg x + q x ≤ 23*err d

private theorem equal_counts {X : Type} (A : Finset X) (p : X → Prop)
    {u v : DecidablePred p} : (@Finset.filter X p u A).card = (@Finset.filter X p v A).card := by
  rw [Subsingleton.elim u v]

omit [Fintype V] [Fintype E] [Fintype I] [DecidableEq E] [NeZero d] in
theorem Tests.load_at {Y : I → Finset V} (tests : Tests G D T B Y c a d N p) (x : V) :
    (T.filter fun S => x ∈ S).card ≤ d^p :=
  (equal_counts T (fun S => x ∈ S)).trans_le (tests.few x)

theorem State.step (st : State G D d N j l t r θ γ β) (sch : Schedule d N j p θ γ β)
    (hist : History G F d l θ γ) (enough : 2^j ≤ r)
    (tests : Tests G D T B (whole L Z) c a d N p) (pads : Pads G D T B L Z a d N) :
    ∃ (M : Fin (2^j) → Finset E) (Q : V → Finset E) (K : Finset E)
      (J : SimpleGraph V) (_ : DecidableRel J.Adj) (q : V → ℕ),
      let C := erasedSet (univ \ univ.biUnion M) Q
      let H := successor G C K (simpleNames J) q d
      Step G D F T L Z a d N j t γ M Q K J q ∧
      State H (originals C K D J.edgeSet q d) d N j (l+1) (t-2^j) (r-2^j) θ γ β ∧
      History H (clone (Copies d) F ⊔ H.view univ) d (l+1) θ γ := by
  let P := sch.plan
  have limit := (Nat.le_add_right _ _).trans st.budget
  have high := st.stop.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  obtain ⟨M,pick⟩ := st.choose P (le_refl (2^j)) tests.load_at tests.size
  obtain ⟨Q,er,inc,entering,leaving,side⟩ := EraseAll.of_pick_side sch.choose pick tests sch.room P.w
    P.gp limit high st.td st.reg st.used sch.scale
  let C := erasedSet (univ \ univ.biUnion M) Q
  have sub : G.view C ≤ F := (G.view_mono (subset_univ _)).trans hist.1
  have low (z) : F.degree z ≤ 2*d := by
    have le : (F.degree z:ℝ) ≤ 2*d := by
      linarith only [hist.2 z,sch.room.bound P.w limit,sch.room.spare,
        mul_le_mul_of_nonneg_right sch.gl (Nat.cast_nonneg (α := ℝ) d),
        Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast le
  have stars (z) : G.star (C ∩ D) z ⊆ G.star D z := filter_subset_filter _ inter_subset_right
  obtain ⟨K,J,adj,q,avail,b,safe,less,rest,_⟩ :=
    P.repair pick limit high st.td st.reg st.mu st.gap tests.singles st.used er sch.room
      L Z (C ∩ D) F sub low inter_subset_left (fun _ _ _ => Subset.rfl) sch.area pads.size
      (fun i z hz e he => pads.cross i z hz e (stars z he))
      (fun i z hz => (pads.simple i z hz).mono (stars z)) pads.sepL pads.sepZ pads.sep
      (fun i => side _ (pads.left i)) (fun i => side _ (pads.right i))
  obtain ⟨next,hist',edit⟩ := st.advance P hist enough pick tests.singles er b
  refine ⟨M,Q,K,J,adj,q,⟨pick,er,b,avail.trans inter_subset_right,safe,inc,less,rest,?_,edit⟩,
    next,hist'⟩
  intro i
  exact pick.st_ds er (L i) (Z i) (B i) (pads.opposite i) P.w.dp sch.np P.w.small
    (tests.param i).1 P.gp sch.gl (pads.order i) (pads.offset i) (pads.left i) (pads.right i)
    (leaving i) (entering i)

end
end MultiTotal.Stage
