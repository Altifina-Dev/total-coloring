import MultiTotal.Permute

/-! Complete Step 3. If one vertex uses a boundary color, the spare
replaces that color on the (at most one) incident interior edge. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical

variable {V E : Type} [Fintype E] {G : Graph V E} {S : Finset V}
  {k z : ℕ} {u w : V → ℕ} {c d : E → ℕ}

theorem Interior.repair {x : V} {s : ℕ}
    (h : G.Interior S (S.erase x) ((range k).erase s) w c d)
    (hs : s < k) (hv : ∀ v ∈ S, w v ≠ s) (hb : ∀ e ∈ G.boundary S, c e ≠ s) :
    ∃ a, G.Interior S S (range k) w c a := by
  let a (e : E) := if G.Inc x e ∧ d e = w x then s else d e
  have fresh (e : E) (he : e ∈ G.inside S) : d e ≠ s := (mem_erase.mp (h.mem e he)).1
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro e he
    unfold a
    split
    · exact mem_range.mpr hs
    · exact mem_of_mem_erase (h.mem e he)
  · intro v e he f hf eq
    apply h.proper v he hf
    have ne := fresh e (G.mem_star.mp he).1
    have nf := fresh f (G.mem_star.mp hf).1
    unfold a at eq
    split at eq <;> split at eq <;> grind
  · intro e he v hvs inc
    unfold a
    split
    · exact (hv v hvs).symm
    · rename_i keep
      by_cases eq : v = x
      · subst v
        exact fun e' => keep ⟨inc, e'⟩
      exact h.avoid e he v (mem_erase.mpr ⟨eq, hvs⟩) inc
  · intro e he b hbe v i j
    unfold a
    split
    · exact (hb b hbe).symm
    · exact h.cross e he b hbe v i j

theorem Assigned.realize (ass : G.Assigned S k u c w) (ext : G.Exterior S k z u c)
    (rep : ∃ U C, G.Represent S k U C)
    (fewer : 2 * S.card ≤ (G.boundary S).card → ∃ U C, G.Represent S (k - 1) U C) :
    ∃ d, G.Interior S S (range k) w c d := by
  have hb (e : E) (he : e ∈ G.boundary S) : c e ∈ range k := by
    have out : e ∈ G.outside S := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
      obtain ⟨_, a, b⟩ := mem_filter.mp h
      exact (mem_filter.mp he).2 (iff_of_true a b)
    exact mem_range.mpr (ext.edge e out).1
  rcases ass.plan with free | ⟨large, x, _, free, s, hs, hv, he⟩
  · obtain ⟨U, C, h⟩ := rep
    exact h.prescribe ext ass (Subset.refl _) free hb
      (fun v i => mem_range.mpr (ass.vert _ i)) (Equiv.refl _) (fun _ i => mem_range.mpr i)
  · obtain ⟨U, C, h⟩ := fewer large
    have ok (i : ℕ) (hi : i < k - 1) :
        Equiv.swap s (k - 1) i ∈ (range k).erase s := by
      by_cases eq : i = s
      · subst i
        rw [Equiv.swap_apply_left, mem_erase, mem_range]
        omega
      rw [Equiv.swap_apply_of_ne_of_ne eq hi.ne, mem_erase, mem_range]
      omega
    obtain ⟨a, ha⟩ := h.prescribe ext ass (erase_subset x S)
      (fun v h' => free v (mem_of_mem_erase h') (mem_erase.mp h').1)
      (fun e h' => mem_erase.mpr ⟨he e h', hb e h'⟩)
      (fun v h' => mem_erase.mpr ⟨hv v (mem_of_mem_erase h'),
        mem_range.mpr (ass.vert v (mem_of_mem_erase h'))⟩) _ ok
    exact ha.repair hs hv he

theorem Interior.glue (h : G.Interior S S (range k) w c d)
    (ext : G.Exterior S k z u c) (ass : G.Assigned S k u c w) : G.Total k := by
  let f (v : V) := if v ∈ S then w v else u v
  let g (e : E) := if e ∈ G.inside S then d e else c e
  have out {e : E} (he : e ∉ G.inside S) : e ∈ G.outside S :=
    mem_sdiff.mpr ⟨mem_univ _, he⟩
  have ins {e : E} {v : V} (he : e ∈ G.inside S) (hi : G.Inc v e) : v ∈ S := by
    obtain ⟨_, a, b⟩ := mem_filter.mp he
    rcases hi with rfl | rfl
    · exact a
    · exact b
  have bd {e : E} {v : V} (he : e ∉ G.inside S) (hv : v ∈ S) (hi : G.Inc v e) :
      e ∈ G.boundary S := by
    refine mem_filter.mpr ⟨mem_univ _, fun iff' => he (mem_filter.mpr ⟨mem_univ _, ?_⟩)⟩
    rcases hi with rfl | rfl
    · exact ⟨hv, iff'.mp hv⟩
    · exact ⟨iff'.mpr hv, hv⟩
  have diff {v : V} {e b : E} (he : e ∈ G.inside S) (hb : b ∉ G.inside S)
      (ie : G.Inc v e) (ib : G.Inc v b) : d e ≠ c b :=
    h.cross e he b (bd hb (ins he ie) ib) v ie ib
  refine ⟨f, g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    unfold f
    split
    · exact ass.vert _ (by assumption)
    · exact ext.vert v
  · intro e
    unfold f
    split <;> split
    · rename_i a b
      exact fun he => G.ne e (ass.inj a b he)
    · rename_i a b
      have be : e ∈ G.boundary S := mem_filter.mpr ⟨mem_univ _, fun r => b (r.mp a)⟩
      exact ass.adj _ a _ be (Or.inl rfl) _ (Or.inr rfl) b
    · rename_i a b
      have be : e ∈ G.boundary S := mem_filter.mpr ⟨mem_univ _, fun r => a (r.mpr b)⟩
      exact (ass.adj _ b _ be (Or.inr rfl) _ (Or.inl rfl) a).symm
    · rename_i a _
      exact ext.adj _ (out fun he => a (mem_filter.mp he).2.1)
  · intro v e he b hb eq
    have ie := (G.mem_star.mp he).2
    have ib := (G.mem_star.mp hb).2
    unfold g at eq
    split at eq <;> split at eq
    · rename_i a b'
      exact h.proper v (G.mem_star.mpr ⟨a, ie⟩) (G.mem_star.mpr ⟨b', ib⟩) eq
    · rename_i a b'
      exact (diff a b' ie ib eq).elim
    · rename_i a b'
      exact (diff b' a ib ie eq.symm).elim
    · rename_i a b'
      exact ext.proper v (G.mem_star.mpr ⟨out a, ie⟩) (G.mem_star.mpr ⟨out b', ib⟩) eq
  · intro e
    unfold g
    split
    · rename_i he
      refine ⟨mem_range.mp (h.mem e he), fun v hv => ?_⟩
      have i := ins he hv
      simpa only [f, ite_eq_left i] using h.avoid e he v i hv
    · rename_i he
      refine ⟨(ext.edge e (out he)).1, fun v hv => ?_⟩
      unfold f
      split
      · rename_i i
        exact ass.avoid v i e (bd he i hv) hv
      · exact (ext.edge e (out he)).2 v hv

end MultiTotal.Graph
