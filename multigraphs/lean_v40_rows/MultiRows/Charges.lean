import MultiPhysical.Host

/-! An incidence is counted once for each endpoint in the shore.
Projection preserves the sum whenever every name touching the
projected shore survives and the shores have the same preimage. -/

namespace MultiTotal.Rows

open Finset Physical
open scoped Classical
noncomputable section

variable {V E X F W : Type} [Fintype F] (G : Graph V E) (H : Graph X F)
    (T : Finset X) (v : V ↪ ↥T)

theorem select_bound (O : Finset F) (x : ↥T) :
    ((hostGraph G H T v).star (select H T E O) x).card ≤ H.deg x.val := by
  rw [star_card]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem select_sum (J : Graph W F) (f : X → W)
    (ha : ∀ e, J.a e = f (H.a e)) (hb : ∀ e, J.b e = f (H.b e))
    (O : Finset F) (A : Finset ↥T) (L : Finset W)
    (same : ∀ x : ↥T, x ∈ A ↔ f x.val ∈ L)
    (keep : ∀ x ∈ L, ∀ e, J.Inc x e → e ∈ kept H T) :
    (∑ x ∈ A, (((hostGraph G H T v).star (select H T E O) x).card : ℝ)) =
      ∑ x ∈ L, ((J.star O x).card : ℝ) := by
  have eq (x) (hx : x ∈ L) : J.star (keepSet H T O) x = J.star O x := by
    ext e
    rw [Graph.mem_star,Graph.mem_star,mem_keepSet]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,keep x hx e h.2⟩,h.2⟩⟩
  refine Eq.trans ?_ (sum_congr rfl fun x hx => congrArg (fun s : Finset F => (s.card : ℝ))
    (eq x hx))
  rw [← Nat.cast_sum,← Nat.cast_sum,Nat.cast_inj,Graph.sum_inc,Graph.sum_inc,select,sum_map]
  refine sum_bij (fun e _ => e.val) ?_ ?_ ?_ ?_
  · intro e he
    exact (mem_keepSet H T O _).mpr ⟨(mem_filter.mp he).2,e.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨mem,hk⟩ := (mem_keepSet H T O _).mp he
    exact ⟨⟨e,hk⟩,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩
  · intro e _
    have a : (hostGraph G H T v).a (.inl e) ∈ A ↔ J.a e.val ∈ L := by
      rw [ha]
      exact same _
    have b : (hostGraph G H T v).b (.inl e) ∈ A ↔ J.b e.val ∈ L := by
      rw [hb]
      exact same _
    simp only [Function.Embedding.inl_apply,a,b]

end
end MultiTotal.Rows
