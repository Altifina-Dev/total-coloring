import MultiDivision.Bip
import MultiDivision.Incidences
import MultiTotal.Counts

/-! Subtract the incidence counts on two groups of representatives.
The non-real edges between groups cancel. A color used at the center
leaves one signed incidence at its other endpoint. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E L : Type} {G : Graph V E} {R : Finset E} {A B : Finset V} {z : V}

structure SpokeData (G : Graph V E) (R : Finset E) (A B : Finset V) (z : V) : Prop where
  sep : Disjoint A B
  out : z ∉ A ∪ B
  free : ∀ e, G.Inc z e → e ∉ R
  ends : ∀ e, G.Inc z e → G.a e ∈ A ∪ B ∨ G.b e ∈ A ∪ B
  cross : ∀ e, e ∉ R → ¬G.Inc z e → (G.a e ∈ A ∪ B ∨ G.b e ∈ A ∪ B) →
    (G.a e ∈ A ∧ G.b e ∈ B) ∨ (G.a e ∈ B ∧ G.b e ∈ A)

private def sideValue (G : Graph V E) (A B : Finset V) (e : E) : ℤ :=
  (((if G.a e ∈ A then 1 else 0) + (if G.b e ∈ A then 1 else 0) : ℕ) : ℤ) -
    ((if G.a e ∈ B then 1 else 0) + (if G.b e ∈ B then 1 else 0) : ℕ)

private theorem side_sum (G : Graph V E) (A B : Finset V) (D : Finset E) :
    (MultiTotal.Group.incidences G D A : ℤ) - MultiTotal.Group.incidences G D B =
      ∑ e ∈ D, sideValue G A B e := by
  unfold MultiTotal.Group.incidences
  rw [G.sum_inc,G.sum_inc,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  rfl

private theorem SpokeData.off (h : SpokeData G R A B z) (e : E)
    (added : e ∉ R) (off : ¬G.Inc z e) : sideValue G A B e = 0 := by
  by_cases touch : G.a e ∈ A ∪ B ∨ G.b e ∈ A ∪ B
  · rcases h.cross e added off touch with ⟨a,b⟩|⟨a,b⟩
    · simp [sideValue,a,b,disjoint_left.mp h.sep a,disjoint_left.mp h.sep.symm b]
    · simp [sideValue,a,b,disjoint_left.mp h.sep.symm a,disjoint_left.mp h.sep b]
  simp only [mem_union,not_or] at touch
  simp [sideValue,touch.1.1,touch.1.2,touch.2.1,touch.2.2]

private theorem SpokeData.unit (h : SpokeData G R A B z) (e : E)
    (atZ : G.Inc z e) : |sideValue G A B e| = 1 := by
  have ends := h.ends e atZ
  have off := h.out
  simp only [mem_union,not_or] at off
  rcases atZ with a|b
  · have other := ends.resolve_left (by rw [a]; exact h.out)
    rcases mem_union.mp other with left|right
    · simp [sideValue,a,left,off.1,off.2,disjoint_left.mp h.sep left]
    · simp [sideValue,a,right,off.1,off.2,disjoint_left.mp h.sep.symm right]
  · have other := ends.resolve_right (by rw [b]; exact h.out)
    rcases mem_union.mp other with left|right
    · simp [sideValue,b,left,off.1,off.2,disjoint_left.mp h.sep left]
    · simp [sideValue,b,right,off.1,off.2,disjoint_left.mp h.sep.symm right]

namespace Painting

variable [DecidableEq L] (M : G.Painting L)

/-- Real names are counted at both endpoints, including two contributions
of the same sign when both endpoints belong to the same side. -/
def realOffset (R : Finset E) (A B : Finset V) (i : L) : ℤ :=
  (MultiTotal.Group.incidences G (R.filter fun e => M.color e = i) A : ℤ) -
    MultiTotal.Group.incidences G (R.filter fun e => M.color e = i) B - ((A.card : ℤ) - B.card)

theorem spoke_identity [Fintype E] (h : SpokeData G R A B z) :
    ∃ spoke : L → ℤ, (∀ i, |spoke i| = if M.hit i z then 1 else 0) ∧
      ∀ i, (M.coverage A i : ℤ) - M.coverage B i =
        (MultiTotal.Group.incidences G (R.filter fun e => M.color e = i) A : ℤ) -
        MultiTotal.Group.incidences G (R.filter fun e => M.color e = i) B + spoke i := by
  let colors (i : L) := univ.filter fun e => M.color e = i
  let added (i : L) := (colors i).filter fun e => e ∉ R
  refine ⟨fun i => ∑ e ∈ added i, sideValue G A B e,?_,?_⟩
  · intro i
    change |∑ e ∈ added i, sideValue G A B e| = _
    by_cases hit : M.hit i z
    · rw [ite_eq_left hit]
      obtain ⟨e,atZ,eq⟩ := hit
      have mem : e ∈ added i := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,h.free e atZ⟩
      rw [sum_eq_single_of_mem e mem]
      · exact h.unit e atZ
      intro t ht ne
      obtain ⟨color,add⟩ := mem_filter.mp ht
      exact h.off t add (fun inc => ne (M.proper inc atZ ((mem_filter.mp color).2.trans eq.symm)))
    · rw [ite_eq_right hit,← abs_zero (α := ℤ)]
      apply congrArg abs
      refine sum_eq_zero fun e he => ?_
      obtain ⟨color,add⟩ := mem_filter.mp he
      exact h.off e add (fun inc => hit ⟨e,inc,(mem_filter.mp color).2⟩)
  · intro i
    have old : (colors i).filter (fun e => e ∈ R) = R.filter fun e => M.color e = i := by
      ext e
      simp [colors,and_comm]
    rw [← M.color_incidences A i,← M.color_incidences B i,side_sum,side_sum,← old]
    exact (sum_filter_add_sum_filter_not (colors i) (fun e => e ∈ R) (sideValue G A B)).symm

end Painting

theorem PairedParts.Balanced.replaced_spoke [Fintype E] [Fintype L] [DecidableEq L]
    {M : G.Painting L} {F : PairedParts V} {w τ : ℕ} {θ : ℝ} (h : F.Balanced M)
    (data : SpokeData G R A B z) (hs : A ∪ B ∈ F.parts)
    (missed : (∑ x ∈ A ∪ B, (Fintype.card L - G.deg x)) = τ)
    (slack : MultiTotal.Group.Slack (Fintype.card L) w θ (G.deg z) τ) :
    Bits.ReplacementBounds (M.realOffset R A B) (Fintype.card L) (G.deg z) τ θ := by
  obtain ⟨spoke,use,id⟩ := M.spoke_identity data
  obtain ⟨one,degree⟩ := PairedParts.Balanced.spoke_total M z spoke use
  refine h.replaced data.sep hs _ spoke ?_ one degree missed slack
  intro i
  rw [id,Painting.realOffset]
  omega

end
end MultiTotal.Graph
