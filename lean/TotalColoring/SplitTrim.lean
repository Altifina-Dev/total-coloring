import TotalColoring.SplitOrientation
import TotalColoring.SplitSubgraph

/-! Section 3. In a balanced orientation of a regular graph, the two
copies of the vertex set form a regular bipartite graph. Remove perfect
matchings between the copies until the desired degree is reached. -/

namespace TotalColoring.Split

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

private theorem remove_one {A B : Finset (V × V)} (sub : B ⊆ A) {n : ℕ}
    (p : V × V → Prop) [DecidablePred p] (full : (A.filter p).card = n + 1)
    (one : (B.filter p).card = 1) : ((A \ B).filter p).card = n := by
  have eq := congrArg (fun U : Finset (V × V) => (U.filter p).card) (union_sdiff_of_subset sub)
  rw [filter_union, card_union_of_disjoint
    (sdiff_disjoint.symm.mono (filter_subset _ _) (filter_subset _ _)), full, one] at eq
  omega

variable [Fintype V]

private theorem permutation (A : Finset (V × V)) {n : ℕ} (pos : 0 < n)
    (reg : ∀ x, (outgoing A x).card = n ∧ (incoming A x).card = n) :
    ∃ f : Equiv.Perm V, ∀ x, (x, f x) ∈ A := by
  let row (x : V) := (outgoing A x).image Prod.snd
  have hall (S : Finset V) : S.card ≤ (S.biUnion row).card := by
    let T := S.biUnion row
    have sub : (A.filter fun e => e.1 ∈ S) ⊆ A.filter fun e => e.2 ∈ T := by
      intro e he
      obtain ⟨ha, hx⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨ha, mem_biUnion.mpr ⟨e.1, hx, (mem_outgoing_image _ _).mpr ha⟩⟩
    have count := card_le_card sub
    rw [← sum_card_fiberwise_eq_card_filter A S Prod.fst,
      ← sum_card_fiberwise_eq_card_filter A T Prod.snd] at count
    change (∑ x ∈ S, (outgoing A x).card) ≤ ∑ y ∈ T, (incoming A y).card at count
    simp only [fun x => (reg x).1, fun x => (reg x).2, sum_const, smul_eq_mul] at count
    exact Nat.le_of_mul_le_mul_right count pos
  obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩),
    fun x => (mem_outgoing_image x (f x)).mp (ok x)⟩

theorem trim_arcs (A : Finset (V × V)) {n t : ℕ}
    (reg : ∀ x, (outgoing A x).card = n ∧ (incoming A x).card = n) (le : t ≤ n) :
    ∃ U ⊆ A, ∀ x, (outgoing U x).card = t ∧ (incoming U x).card = t := by
  induction n generalizing A with
  | zero =>
    have eq : t = 0 := by omega
    subst t
    exact ⟨A, Subset.rfl, reg⟩
  | succ n ih =>
    by_cases same : t = n + 1
    · subst t
      exact ⟨A, Subset.rfl, reg⟩
    obtain ⟨f, hf⟩ := permutation A (Nat.succ_pos n) reg
    let B := A.filter fun e => f e.1 = e.2
    have sub : B ⊆ A := filter_subset _ _
    have next (x : V) : (outgoing (A \ B) x).card = n ∧ (incoming (A \ B) x).card = n := by
      have out : outgoing B x = {(x, f x)} := by
        ext e
        simp only [outgoing, B, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨_, eq⟩, hx⟩
          exact Prod.ext hx (eq.symm.trans (congrArg f hx))
        · rintro rfl
          exact ⟨⟨hf x, rfl⟩, rfl⟩
      have inc : incoming B x = {(f.symm x, x)} := by
        ext e
        simp only [incoming, B, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨_, eq⟩, hx⟩
          exact Prod.ext (f.eq_symm_apply.mpr (eq.trans hx)) hx
        · rintro rfl
          have edge := hf (f.symm x)
          rw [f.apply_symm_apply] at edge
          exact ⟨⟨edge, f.apply_symm_apply x⟩, rfl⟩
      exact ⟨remove_one sub (fun e => e.1 = x) (reg x).1 (by rw [← outgoing, out, card_singleton]),
        remove_one sub (fun e => e.2 = x) (reg x).2 (by rw [← incoming, inc, card_singleton])⟩
    obtain ⟨U, hu, good⟩ := ih (A \ B) next (by omega)
    exact ⟨U, hu.trans sdiff_subset, good⟩

theorem trim (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ}
    (reg : G.IsRegularOfDegree k) (even : Even k) (low : Even m) (le : m ≤ k) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ H.IsRegularOfDegree m := by
  obtain ⟨A, h⟩ := orient G (fun x => by rw [reg x]; exact even)
  obtain ⟨n, rfl⟩ := even
  obtain ⟨t, rfl⟩ := low
  have counts (x : V) : (outgoing A x).card = n ∧ (incoming A x).card = n := by
    have deg := (h.degrees x).trans (reg x)
    have bal := h.balance x
    omega
  obtain ⟨U, sub, good⟩ := trim_arcs A counts (show t ≤ n by omega)
  refine ⟨graphOf G U, inferInstance, graphOf_le G U, fun x => ?_⟩
  rw [h.graphOf_degree sub x, (good x).1, (good x).2]

end TotalColoring.Split
