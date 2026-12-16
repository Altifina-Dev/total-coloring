import MultiGrouped.Pack
import MultiFactors.Numbers

/-! Pack both shores of a bipartite core separately so names joining the
two shores always have distinct labels. An ordinary core has no right shore. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical

variable {V E : Type} [DecidableEq V] (G : Graph V E)

structure Labels (A : Finset E) (L R : Finset V) (μ D : ℕ) (θ : ℝ) where
  l : ℕ
  r : ℕ
  f : V → Fin l ⊕ Fin r
  left : ∀ x ∈ L, ∃ t, f x = .inl t
  right : ∀ x ∈ R, ∃ t, f x = .inr t
  proper : ∀ e ∈ A, G.a e ∈ L ∪ R → G.b e ∈ L ∪ R → f (G.a e) ≠ f (G.b e)
  load : ∀ i, ∑ x ∈ (L ∪ R).filter (fun x => f x = i), ((G.star A x).card:ℝ) ≤ 8*θ*D
  parity : (l+r)%2 = (L ∪ R).card%2
  large : 10000*μ ≤ l
  paired : r ≠ 0 → 10000*μ ≤ r ∧ 0.999 * ((max l r:ℕ):ℝ) ≤ ((min l r:ℕ):ℝ) ∧
    l+R.card = r+L.card
  size : ((l+r:ℕ):ℝ) ≤ Division.numberBound μ D (∑ x ∈ L ∪ R, ((G.star A x).card:ℝ)) θ
  ordinary : R = ∅ → r = 0

theorem labels (A : Finset E) (L R : Finset V) {μ D : ℕ} {θ : ℝ}
    (mp : 1 ≤ μ) (dp : 0 < D) (tp : 0 < θ) (dis : Disjoint L R)
    (wt : ∀ x ∈ L ∪ R, ((G.star A x).card:ℝ) ≤ 2*(θ*D))
    (diff : R.Nonempty → (D:ℝ)*|(L.card:ℝ)-R.card| ≤
      ∑ x ∈ L ∪ R, ((G.star A x).card:ℝ)) :
    Nonempty (G.Labels A L R μ D θ) := by
  let b := ∑ x ∈ L ∪ R, ((G.star A x).card:ℝ)
  have bn : 0 ≤ b := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have up : 0 < θ*(D:ℝ) := by positivity
  have shore (S : Finset V) (sub : S ⊆ L ∪ R) {t : ℕ}
      (room : Real.sqrt (2*b) + b/(6*(θ*D)) < (t:ℝ)) :=
    G.pack_names S A bn up (fun x hx => wt x (sub hx))
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _) room
  by_cases ne : R.Nonempty
  · obtain ⟨l,r,eq,par,large,ratio,room,size⟩ :=
      Division.bipartite_numbers μ D L.card R.card b θ mp dp tp bn (diff ne)
    obtain ⟨a,pa,la⟩ := shore L subset_union_left (room.trans_le (Nat.cast_le.mpr (min_le_left l r)))
    obtain ⟨c,pc,lc⟩ := shore R subset_union_right (room.trans_le (Nat.cast_le.mpr (min_le_right l r)))
    let f : V → Fin l ⊕ Fin r := fun x => if x ∈ L then .inl (a x) else .inr (c x)
    have left (x : V) (hx : x ∈ L) : f x = .inl (a x) := by simp [f,hx]
    have right (x : V) (hx : x ∈ R) : f x = .inr (c x) := by
      have out : x ∉ L := fun xl => disjoint_left.mp dis xl hx
      simp [f,out]
    refine ⟨⟨l,r,f,fun x hx => ⟨_,left x hx⟩,fun x hx => ⟨_,right x hx⟩,?_,?_,
      by rwa [card_union_of_disjoint dis],large.trans (min_le_left _ _),
      fun _ => ⟨large.trans (min_le_right _ _),ratio,eq⟩,size,fun h => (ne.ne_empty h).elim⟩⟩
    · intro e he ha hb
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · rw [left _ ha,left _ hb]
        exact fun h => pa e he ha hb (Sum.inl.inj h)
      · simp [left _ ha,right _ hb]
      · simp [right _ ha,left _ hb]
      · rw [right _ ha,right _ hb]
        exact fun h => pc e he ha hb (Sum.inr.inj h)
    · intro i
      rw [mul_assoc]
      cases i with
      | inl t =>
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)) (la t)
        intro x hx
        obtain ⟨inS,eqf⟩ := mem_filter.mp hx
        rcases mem_union.mp inS with xl | xr
        · rw [left _ xl] at eqf
          exact mem_filter.mpr ⟨xl,Sum.inl.inj eqf⟩
        · rw [right _ xr] at eqf
          contradiction
      | inr t =>
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)) (lc t)
        intro x hx
        obtain ⟨inS,eqf⟩ := mem_filter.mp hx
        rcases mem_union.mp inS with xl | xr
        · rw [left _ xl] at eqf
          contradiction
        · rw [right _ xr] at eqf
          exact mem_filter.mpr ⟨xr,Sum.inr.inj eqf⟩
  · have emp := not_nonempty_iff_eq_empty.mp ne
    obtain ⟨l,par,large,room,size⟩ := Division.ordinary_numbers μ D (L ∪ R).card b θ mp dp tp bn
    obtain ⟨a,pa,la⟩ := shore (L ∪ R) (Subset.refl _) room
    refine ⟨⟨l,0,fun x => .inl (a x),fun x _ => ⟨a x,rfl⟩,?_,?_,?_,par,large,?_,size,
      fun _ => rfl⟩⟩
    · intro x hx
      exact (ne ⟨x,hx⟩).elim
    · exact fun e he ha hb eq => pa e he ha hb (Sum.inl.inj eq)
    · rintro (t|t)
      · simpa only [Sum.inl.injEq,mul_assoc] using la t
      · exact Fin.elim0 t
    · exact fun h => (h rfl).elim

end MultiTotal.Graph
