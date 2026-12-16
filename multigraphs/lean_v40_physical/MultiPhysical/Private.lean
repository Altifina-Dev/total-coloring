import MultiPhysical.Link
import MultiPhysical.Tally
import MultiGroupBalance.Parity

/-! Only private pairs lie outside the retained names. Their endpoints
preserve membership of an ordinary core and cross the shores of a
paired core. At regular vertices, every name is an original one. -/

namespace MultiTotal.Physical

open Finset Division
open scoped Classical
noncomputable section

variable {V E I J C : Type} {t p : ℕ} {G : Graph V E} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] {T : Frame P C}
    {L Z : I → Finset V} {A : Finset E}
    {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)}
    (h : Restriction.Family T L Z A M D F) (K : Finset E)

theorem private_same (U : Finset V) (same : ∀ c x y, (x,y) ∈ D c → (x ∈ U ↔ y ∈ U)) :
    ∀ e ∉ surviving M D K, (unionGraph h K).a e ∈ U ↔ (unionGraph h K).b e ∈ U := by
  rintro ⟨c,e | e | e⟩ out
  · exact (out (actual_mem _ _ _ c e)).elim
  · exact same c _ _ e.property
  · exact (notMem_empty _ e.property).elim

theorem private_across (U W : Finset V)
    (opp : ∀ c x y, (x,y) ∈ D c → (x ∈ U ↔ y ∈ W) ∧ (y ∈ U ↔ x ∈ W)) :
    GroupBalance.Across (unionGraph h K) U W (surviving M D K) := by
  rintro ⟨c,e | e | e⟩ out
  · exact (out (actual_mem _ _ _ c e)).elim
  · obtain ⟨a,b⟩ := opp c _ _ e.property
    change (e.val.1 ∈ U ∧ e.val.2 ∈ W) ∨ (e.val.1 ∈ W ∧ e.val.2 ∈ U) ∨
      (e.val.1 ∉ U ∪ W ∧ e.val.2 ∉ U ∪ W)
    simp only [mem_union]
    tauto
  · exact (notMem_empty _ e.property).elim

private theorem coverage_of_inc (Y : (unionGraph h K).Painting (Fin t)) (U : Finset V)
    (B : Finset (Name (cut M K) D (emptyPairs V t)))
    (keep : ∀ x ∈ U, ∀ e, (unionGraph h K).Inc x e → e ∈ B) (c : Fin t) :
    Y.coverage U c = GroupBalance.count Y U B c := by
  rw [← GroupBalance.count_all]
  refine sum_congr rfl fun x hx => ?_
  have eq : (unionGraph h K).star univ x = (unionGraph h K).star B x := by
    ext e
    rw [Graph.mem_star,Graph.mem_star,and_iff_right (mem_univ _)]
    exact ⟨fun inc => ⟨keep x hx e inc,inc⟩,And.right⟩
  rw [eq]

theorem coverage_actual_of (Y : (unionGraph h K).Painting (Fin t)) (U : Finset V)
    (reg : U ⊆ P.X ∪ P.W) (c : Fin t) :
    Y.coverage U c = GroupBalance.count Y U (surviving M D K) c :=
  coverage_of_inc h K Y U _ (fun x hx => stays_actual h K x (reg hx)) c

theorem coverage_mask_of (Y : (unionGraph h K).Painting (Fin t)) (U : Finset V)
    (reg : U ⊆ P.X ∪ P.W) (Z' : Finset E)
    (keep : ∀ e ∈ K, ∀ x ∈ U, G.Inc x e → e ∈ Z') (c : Fin t) :
    Y.coverage U c = GroupBalance.count Y U (mask (cut M K) D (emptyPairs V t) Z') c := by
  refine coverage_of_inc h K Y U _ ?_ c
  intro x hx e inc
  rcases e with ⟨a,b | b | b⟩
  · have yes : b.val ∈ Z' := keep b.val (cut_le M K a b.property) x hx inc
    exact (mem_mask (cut M K) D (emptyPairs V t) Z').mpr ⟨a,b,rfl,yes⟩
  · have eq := Iteration.pairStar_regular (T := T) (h.pairs a) x (reg hx)
    have mem : b.val ∈ Iteration.pairStar (D a) x := mem_filter.mpr ⟨b.property,inc⟩
    rw [eq] at mem
    exact (notMem_empty _ mem).elim
  · exact (notMem_empty _ b.property).elim

theorem coverage_actual (U : Finset V) (reg : U ⊆ P.X ∪ P.W) (c : Fin t) :
    (coloring h K).coverage U c = GroupBalance.count (coloring h K) U (surviving M D K) c :=
  coverage_actual_of h K (coloring h K) U reg c

theorem coverage_mask (U : Finset V) (reg : U ⊆ P.X ∪ P.W) (Z' : Finset E)
    (keep : ∀ e ∈ K, ∀ x ∈ U, G.Inc x e → e ∈ Z') (c : Fin t) :
    (coloring h K).coverage U c =
      GroupBalance.count (coloring h K) U (mask (cut M K) D (emptyPairs V t) Z') c :=
  coverage_mask_of h K (coloring h K) U reg Z' keep c

theorem signed_total (U W : Finset V) {m n : ℕ} (eq : m + W.card = U.card + n)
    (keep : ∀ x ∈ U ∪ W, ∀ e, G.Inc x e → e ∈ K) :
    (∑ c, GroupBalance.signed (coloring h K) U W (surviving M D K) c) =
      Restriction.hits G M U - Restriction.hits G M W - t*((m:ℝ)-n) := by
  have hits (S : Finset V) (sub : S ⊆ U ∪ W) :
      Restriction.hits G (cut M K) S = Restriction.hits G M S := by
    refine sum_congr rfl fun c _ => sum_congr rfl fun x hx => ?_
    have eq : G.star (cut M K c) x = G.star (M c) x := by
      ext e
      rw [Graph.mem_star,Graph.mem_star,mem_cut]
      exact ⟨fun he => ⟨he.1.1,he.2⟩,
        fun he => ⟨⟨he.1,keep x (sub hx) e he.2⟩,he.2⟩⟩
    rw [eq]
  have diff : (U.card:ℝ) - W.card = (m:ℝ) - n := by
    have sum : (m:ℝ) + W.card = (U.card:ℝ) + n := by exact_mod_cast eq
    linarith only [sum]
  simp only [GroupBalance.signed,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,surviving,total_actual,hits U subset_union_left,hits W subset_union_right,diff,
    mul_sub]

theorem signed_bound (U W : Finset V) {m n : ℕ} {b : ℝ} (eq : m + W.card = U.card + n)
    (keep : ∀ x ∈ U ∪ W, ∀ e, G.Inc x e → e ∈ K)
    (old : |Restriction.hits G M U - Restriction.hits G M W - t*((m:ℝ)-n)| ≤ b) :
    |∑ c, GroupBalance.signed (coloring h K) U W (surviving M D K) c| ≤ b := by
  rw [signed_total h K U W eq keep]
  exact old

end
end MultiTotal.Physical
