import MultiMoving.ParitySum
import MultiShortcut.Estimates
import MultiRecolor.Old
import MultiRecolor.New

/-! Label sums for a packed family of paths. A shortcut cancels its
two endpoint labels. The same calculation applies to opposite real
signs and to the ordinary-core indicator modulo two. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C : Type} [DecidableEq V] {D : Type} [AddCommMonoid D]

private theorem between {m : ℕ} (g : V → D) (a b : V) (j : Jumps V m)
    (nd : (vertices m a b j).Nodup) (cancel : ∀ i, g (j i).1 + g (j i).2 = 0) :
    ∑ x ∈ (vertices m a b j).toFinset, g x = g a + g b := by
  induction m generalizing a with
  | zero =>
    rw [vertices, List.nodup_cons, List.mem_singleton] at nd
    simp [vertices, nd.1]
  | succ m ih =>
    rw [vertices, List.nodup_cons, List.nodup_cons] at nd
    rw [vertices, List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp nd.1),
      List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp nd.2.1),
      ih (j 0).2 (Fin.tail j) nd.2.2 (fun i => cancel i.succ),
      ← add_assoc (g (j 0).1), cancel 0, zero_add]

variable [Fintype V] [Fintype C] [DecidableEq C] {S : Finset V}
    {m : ℕ} {T τ : ℝ} {X : System C S m T τ}
    {H : System.Transfers V C} {K : Trial V C m → Prop}

theorem sites_sum (pack : X.Pack H K) (c : C) (f : V → D) :
    ∑ v ∈ packSites K c, f v =
      ∑ q ∈ univ.filter (fun q => K q ∧ q.1 = c), ∑ v ∈ visits q, f v := by
  let L := univ.filter (fun q => K q ∧ q.1 = c)
  have eq : packSites K c = L.biUnion visits := by
    ext v
    rw [mem_packSites, mem_biUnion]
    simp only [L, mem_filter, mem_univ, true_and, and_assoc, changed]
  have dis : (L : Set (Trial V C m)).PairwiseDisjoint visits := by
    intro p hp q hq ne
    obtain ⟨kp, cp⟩ := (mem_filter.mp hp).2
    obtain ⟨kq, cq⟩ := (mem_filter.mp hq).2
    exact disjoint_left.mpr fun _ xp xq => ne (pack.same kp kq (cp.trans cq.symm) xp xq)
  rw [eq]
  exact sum_biUnion dis

variable [Fintype I] [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U Y : C → Finset E} {A B : I → Finset V}
    {μ : ℕ} {u z γ d : ℝ}

theorem PathEstimates.pack_old_total (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (pack : X.Pack H K)
    (agree : ∀ c v, v ∉ H.used c → G.star (Y c) v = G.star (U c) v)
    (f : V → D) (cancel : ∀ i x y, Link A B i x y → f x + f y = 0) (c : C) :
    (∑ v ∈ packSites K c, if ¬(G.star (Y c) v).Nonempty then f v else 0) = 0 := by
  rw [sites_sum pack]
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨kq,cq⟩ := (mem_filter.mp hq).2
  rw [← cq]
  have valid := X.valid q (pack.allowed q kq).2
  let g (v : V) := if ¬(G.star (U q.1) v).Nonempty then f v else 0
  refine Eq.trans (sum_congr rfl ?_) (alternating_sum valid.2.1 valid.2.2 g ?_)
  · intro v hv
    rw [agree _ _ (pack.untouched kq hv)]
  intro v w step
  unfold g
  rcases spec.names.match_name _ (spec.matchings q.1) v w step with
    ⟨e,⟨he,hb⟩,_⟩ | ⟨fv,fw,i,cross⟩
  · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at hb
    have mv : (G.star (U q.1) v).Nonempty := ⟨e,G.mem_star.mpr ⟨he,hb.2.1⟩⟩
    have mw : (G.star (U q.1) w).Nonempty := ⟨e,G.mem_star.mpr ⟨he,hb.2.2⟩⟩
    simp [mv,mw]
  rw [ite_eq_left (not_nonempty_iff_eq_empty.mpr fv),
    ite_eq_left (not_nonempty_iff_eq_empty.mpr fw)]
  exact cancel i v w cross

local notation "L" => extra A B (remain (actual G R u))

set_option maxHeartbeats 1500000 in
theorem PathEstimates.pack_fresh_total (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (pack : X.Pack H K)
    (f : V → D) (cancel : ∀ i x y, Link A B i x y → f x + f y = 0)
    (q : Trial V C m) (hq : K q) :
    (∑ v ∈ visits q, if ¬(G.star (packEdges G R ∅ u (L) K q.1) v).Nonempty then
      f v else 0) = f q.2.1 + f q.2.2.1 := by
  have pos := (pack.allowed q hq).2
  let M := packEdges G R ∅ u (L) K q.1
  let g (x : V) := if ¬(G.star M x).Nonempty then f x else 0
  have endpoint (x : V) (hx : x ∈ visits q) (e : x = q.2.1 ∨ x = q.2.2.1) : g x = f x := by
    refine ite_eq_left ?_
    intro hit
    obtain ⟨y,jump,_⟩ := (packEdges_hit G R ∅ u (L) pack hq hx).mp hit
    exact (not_or.mpr ((X.jump_iff pos x).mp ⟨y,jump⟩).2 e).elim
  have pair (i : Fin (q.2.2.2.1.val + 2)) :
      g (q.2.2.2.2 i).1 + g (q.2.2.2.2 i).2 = 0 := by
    let x := (q.2.2.2.2 i).1
    let y := (q.2.2.2.2 i).2
    have jump : Jump q x y := ⟨i,.inl ⟨rfl,rfl⟩⟩
    change g x + g y = 0
    have lx : (G.star M x).Nonempty ↔ pick G R ∅ u (L) x y ≠ none :=
      packEdges_jump G R ∅ u (L) pack hq jump
    have ly : (G.star M y).Nonempty ↔ pick G R ∅ u (L) x y ≠ none := by
      rw [pick_symm G R ∅ u (L) x y]
      exact packEdges_jump G R ∅ u (L) pack hq jump.symm
    by_cases h : pick G R ∅ u (L) x y = none
    · have cross := spec.names.jump_name q.1 x y (X.jump_positive pos i)
      rw [(spec.names.2.2 q.1).2.2.1,h] at cross
      obtain ⟨j,hj⟩ := cross
      simp only [g,lx,ly,h,ne_eq,not_true_eq_false,not_false_eq_true,ite_true]
      exact cancel j x y hj
    unfold g
    rw [ite_eq_right (not_not.mpr (lx.mpr h)), ite_eq_right (not_not.mpr (ly.mpr h)), add_zero]
  obtain ⟨first,last⟩ := X.ends_visit pos
  exact (between g _ _ _ (X.valid q pos).2.2 pair).trans
    (congrArg₂ (· + ·) (endpoint _ first (.inl rfl)) (endpoint _ last (.inr rfl)))

end
end MultiTotal.Shortcut
