import MultiSurvive.Track
import MultiCut.Origin
import MultiOdd.Away

/-!
Remove the padding incidences at vertices about to be identified.
The reserve names that can still meet any one selected core are
physical. At vertices in a part they form a small fraction of the
reserve. At additional vertices there are none.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N j k : ℕ} (Q : G.PadGraphs P N d)
    {θ : ℝ} {R : Finset (G.padHost P Q).EdgeType} {small : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d
local notation "M" => narrow (H) (X) R

def discard (W : J → Finset (↥(X))) (Y : Finset (H₀).EdgeType) :=
  Y.filter fun e => G.hostReal P Q e.val ∨ ∀ i, (H₀).a e ∉ W i ∧ (H₀).b e ∉ W i

theorem discard_sub (W : J → Finset (↥(X))) (Y : Finset (H₀).EdgeType) :
    discard G P Q W Y ⊆ Y := filter_subset _ _

theorem real_discard (W : J → Finset (↥(X))) {Y : Finset (H₀).EdgeType}
    {e : (H₀).EdgeType} (he : e ∈ Y) (real : G.hostReal P Q e.val) :
    e ∈ discard G P Q W Y := mem_filter.mpr ⟨he,.inl real⟩

theorem discard_at {W : J → Finset (↥(X))} {Y : Finset (H₀).EdgeType}
    {e : (H₀).EdgeType} (he : e ∈ discard G P Q W Y)
    {i : J} {x : ↥(X)} (hx : x ∈ W i) (inc : (H₀).Inc x e) : G.hostReal P Q e.val := by
  refine (mem_filter.mp he).2.resolve_right fun h => ?_
  rcases inc with a | b
  · exact (h i).1 (a.symm ▸ hx)
  · exact (h i).2 (b.symm ▸ hx)

private theorem few_physical (reg : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d)
    (split : Tracks G P Q small j θ R) (low : share j * d - 3 ≤ k)
    (v : ↥(X)) (inner : ∀ x, v = (f) x → ¬ P.exterior x) :
    ((((H).star R v.val).filter (G.hostReal P Q)).card : ℝ) ≤ (k:ℝ)/10000 + 7 := by
  by_cases old : ∃ x, v = (f) x
  · obtain ⟨x,rfl⟩ := old
    have hx := inner x rfl
    unfold Parts.exterior at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    have cap := mul_le_mul_of_nonneg_left (G.kept_cap P reg bounds hi)
      (show 0 ≤ share j by unfold share; positivity)
    have cost := (abs_le.mp (split.2 i x hi).1).2
    change ((((H).star R (.inl x)).filter (G.hostReal P Q)).card : ℝ) ≤ _
    linarith only [cap,cost,low]
  have no : ((H).star R v.val).filter (G.hostReal P Q) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨h,real⟩ := mem_filter.mp he
    have inc := ((H).mem_star.mp h).2
    rcases e with (a | a) | a
    · rcases inc with ha | hb
      · exact old ⟨G.a a.val, Subtype.ext ha.symm⟩
      · exact old ⟨G.b a.val, Subtype.ext hb.symm⟩
    · exact real
    · exact real
  rw [no,card_empty,Nat.cast_zero]
  positivity

theorem few_toward (reg : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d)
    (split : Tracks G P Q small j θ R) (low : share j * d - 3 ≤ k)
    (W : J → Finset (↥(X))) (Y : Finset (H₀).EdgeType) (i : J)
    (v : ↥(X)) (inner : ∀ x, v = (f) x → ¬ P.exterior x) :
    ((((H₀).star ((M) ∩ discard G P Q W Y) v) \ Odd.away (H₀) (W i) v).card : ℝ) ≤
      (k:ℝ)/10000 + 7 := by
  refine le_trans (Nat.cast_le.mpr ?_) (few_physical G P Q reg bounds split low v inner)
  refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ => Subtype.ext)
  intro e he
  obtain ⟨h,off⟩ := mem_sdiff.mp he
  obtain ⟨mark,inc⟩ := (H₀).mem_star.mp h
  obtain ⟨mem,keep⟩ := mem_inter.mp mark
  refine mem_filter.mpr ⟨(H).mem_star.mpr ⟨(mem_narrow _ _).mp mem,
    (induced_inc _ _ _ _).mp inc⟩,?_⟩
  refine (mem_filter.mp keep).2.resolve_right fun dis => off ?_
  exact (H₀).mem_star.mpr ⟨mem_filter.mpr ⟨mem_univ _,dis i⟩,inc⟩

end
end MultiTotal.Stage
