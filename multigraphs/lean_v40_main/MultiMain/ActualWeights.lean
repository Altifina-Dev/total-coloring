import MultiMain.ImbalanceHost
import MultiMain.StageBoundary
import MultiTotalNext.PadShore

/-!
# Nonvirtual incidences in a padding block

For each part the long-side demands include the original incidences
and the added ports. Their sum is exactly the offset times the degree.
Every short-side vertex has zero nonvirtual degree. The estimates also
hold when only some of the nonvirtual names remain.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

private theorem left_count {V E F : Type} [Fintype E] (G : Graph V E) (H : Graph V F)
    (U : Finset (E ⊕ F)) (left : ∀ e ∈ U, e.isLeft) (x : V) :
    ((G.overlay H).star U x).card ≤ G.deg x := by
  let f : E ↪ E ⊕ F := Function.Embedding.inl
  have sub : (G.overlay H).star U x ⊆ (G.star univ x).map f := by
    rintro (e | e) he
    · exact mem_map.mpr ⟨e, G.mem_star.mpr ⟨mem_univ _, ((G.overlay H).mem_star.mp he).2⟩, rfl⟩
    · have h := left _ ((G.overlay H).mem_star.mp he).1
      simp at h
  exact (card_le_card sub).trans_eq (card_map _)

private theorem side_sum {V I : Type} {X Z : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)] (A : ∀ i, (X i ⊕ Z i) ↪ V)
    (w : V → ℕ) (i : I) :
    (∑ x ∈ padSide A (i,true), w x) = ∑ x : X i, w (A i (.inl x)) := by
  rw [padSide, sum_map, sum_filter, Fintype.sum_sum_type]
  simp

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (J : G.PadGraphs P N d) {β : ℝ}

theorem nonvirtual_totals (reg : ∀ x, G.deg x = d) (i : I) :
    let L := padSide (G.padEmbed P N d) (i,true)
    let Z := padSide (G.padEmbed P N d) (i,false)
    (∑ x ∈ L, (G.nonvirtual P N d).deg x) = G.padOffset P d i * d ∧
      ∀ x ∈ Z, (G.nonvirtual P N d).deg x = 0 := by
  constructor
  · rw [side_sum, ← G.padDemand_total P (N := N) reg i]
    exact sum_congr rfl fun x _ => G.nonvirtual_long P i x
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    rcases y with y | z
    · have h := (mem_filter.mp hy).2
      simp at h
    · exact G.nonvirtual_short P i z

variable [DecidableEq (G.PadVertex P N d)]

theorem actual_weights_of_left (r : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (i : I) (load : (G.partLoad P i : ℝ) ≤ β * (d:ℝ)^2)
    (U : Finset (G.padHost P J).EdgeType) (left : ∀ e ∈ U, e.isLeft) :
    let L := padSide (G.padEmbed P N d) (i,true)
    let Z := padSide (G.padEmbed P N d) (i,false)
    let c := fun x => ((G.padHost P J).star U x).card
    (∑ x ∈ L ∪ Z, (c x : ℝ)) ≤ β * (d:ℝ)^2 + 2*d ∧
      (level (L ∪ Z) c 0).card ≤ 1001*N*d := by
  let L := padSide (G.padEmbed P N d) (i,true)
  let Z := padSide (G.padEmbed P N d) (i,false)
  let c := fun x => ((G.padHost P J).star U x).card
  have le (x) : c x ≤ (G.nonvirtual P N d).deg x :=
    left_count (G.nonvirtual P N d) (simpleNames (TotalColoring.Host.join (G.padEmbed P N d) J))
      U left x
  obtain ⟨total,short⟩ := nonvirtual_totals G P (N := N) reg i
  have zero (x) (hx : x ∈ Z) : c x = 0 := Nat.eq_zero_of_le_zero ((le x).trans_eq (short x hx))
  constructor
  · have eq : ∑ x ∈ L, c x = ∑ x ∈ L ∪ Z, c x :=
      sum_subset subset_union_left (fun x hx out => zero x ((mem_union.mp hx).resolve_left out))
    have cap : ∑ x ∈ L ∪ Z, c x ≤ G.padOffset P d i * d := by
      rw [← eq, ← total]
      exact sum_le_sum fun x _ => le x
    have port : ((G.padOffset P d i * d : ℕ) : ℝ) < (G.partLoad P i : ℝ) + 2*d := by
      exact_mod_cast (G.padOffset_bounds P reg r.pos i).2
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr cap).trans (port.le.trans (add_le_add load le_rfl))
  · have sub : level (L ∪ Z) c 0 ⊆ L := by
      intro x hx
      obtain ⟨hx,pos⟩ := mem_filter.mp hx
      exact (mem_union.mp hx).resolve_right (fun hz => pos.ne' (zero x hz))
    have sz : L.card = 1000*N*d :=
      (side_sizes (G.padEmbed P N d) i).1.trans (G.padLong_size P r bounds i)
    exact (card_le_card sub).trans (sz.le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

theorem actual_weights (r : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (i : I) (load : (G.partLoad P i : ℝ) ≤ β * (d:ℝ)^2) :
    let L := padSide (G.padEmbed P N d) (i,true)
    let Z := padSide (G.padEmbed P N d) (i,false)
    let U := univ.filter (fun e : (G.padHost P J).EdgeType => e.isLeft)
    let c := fun x => ((G.padHost P J).star U x).card
    (∑ x ∈ L ∪ Z, (c x : ℝ)) ≤ β * (d:ℝ)^2 + 2*d ∧
      (level (L ∪ Z) c 0).card ≤ 1001*N*d :=
  actual_weights_of_left G P J r bounds reg i load
    (univ.filter (fun e : (G.padHost P J).EdgeType => e.isLeft)) fun _ he => (mem_filter.mp he).2

end
end MultiTotal.Stage
