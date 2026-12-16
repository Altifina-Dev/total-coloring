import MultiSide.LocalSupply
import MultiAttach.Branch

/-! Local replacements for the late coloring. The second occurrence
of p in the model fills its auxiliary cut parameter. These data
make no assertion about the external cut of the replacement. -/

namespace MultiTotal.Replacement

open Finset MultiTotal.Group
open Attach (side side_sep side_load sumAt sumAt_some sumAt_eq)
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    {p : ℕ} {θ : ℝ} {S U W : Finset V} {s : ℤ}

def Ready (S : Finset V) (p : ℕ) (θ : ℝ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (f : V → C),
    2 ≤ Fintype.card C ∧
    (∀ e, G.a e ∈ S → G.b e ∈ S → f (G.a e) ≠ f (G.b e)) ∧
    Attach.Available p p θ (sumAt G S f)

local notation "b₀" => incidences G univ S
local notation "aCount" => incidences G univ U
local notation "bCount" => incidences G univ W

theorem ordinary_data (empty : G.inside S = ∅) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count (b₀) p 0 ≤ p)
    (cap : ∀ v ∈ S, (G.deg v:ℝ) ≤ p/200) :
    ∃ (C : Type) (_ : Fintype C) (f : V → C) (F : Type) (_ : Fintype F)
      (H : Graph C F) (A : Finset C) (z : C) (τ : ℕ),
      2 ≤ Fintype.card C ∧
      (∀ e, G.a e ∈ S → G.b e ∈ S → f (G.a e) ≠ f (G.b e)) ∧
      Attach.Model H p p (sumAt G S f) θ ∧
      Fintype.card C = count (b₀) p 0 + 1 ∧
      univ = insert z A ∧ z ∉ A ∧ (∀ x ∈ S, f x ∈ A) ∧ sumAt G S f z = 0 ∧
      Slack p (b₀) θ (H.deg z) τ ∧
      (∑ x ∈ A, (p - (sumAt G S f x + H.deg x))) = τ := by
  have big := count_lower (b₀) p 0
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨f,ok⟩ := ordinary_classes G univ (S := S) pp le_rfl cap
  obtain ⟨z,τ,a,g,F,inst,H,budget,_,bins,filled,cross⟩ :=
    ordinary _ (weight_total G univ S f) ok.1 even size pos tiny
  have base := Attach.base_of_filled (cut := p) filled budget ok.1
    (by linarith only [pp])
  refine ⟨_,inferInstance,fun v => some (f v),F,inst,H,
    univ.map (Attach.representative _),none,τ,?_,
    fun e a b => (Attach.no_internal G empty e a b).elim,?_,?_,base.group,base.distinct,
    fun x _ => mem_map.mpr ⟨f x,mem_univ _,rfl⟩,?_,?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_fin]
    omega
  · rw [sumAt_some,sumAt_eq]
    exact .ordinary base bins (by rw [Fintype.card_fin]; exact big)
      (by rwa [Fintype.card_fin]) cross
  · rw [Fintype.card_option,Fintype.card_fin]
  · rw [sumAt_some]
    rfl
  · rw [filled.center]
    exact budget
  · rw [sumAt_some,sumAt_eq,sum_map,← base.total]
    exact sum_congr rfl fun i _ => by
      have := base.reps i
      omega

theorem ready_ordinary (empty : G.inside S = ∅) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count (b₀) p 0 ≤ p)
    (cap : ∀ v ∈ S, (G.deg v:ℝ) ≤ p/200) : Ready G S p θ := by
  obtain ⟨C,fin,f,F,inst,H,_,_,_,many,sep,model,_⟩ :=
    ordinary_data G empty even pos tiny size cap
  exact ⟨C,fin,f,many,sep,F,inst,H,model⟩

omit [Fintype V] in
private theorem side_membership {C D : Type} [Fintype C] [Fintype D]
    (f : V → C) (g : V → D) (apart : Disjoint U W) (x : V) (hx : x ∈ U ∪ W) :
    (some (side U f g x) ∈ Side.leftSide C D ↔ x ∈ U) ∧
    (some (side U f g x) ∈ Side.rightSide C D ↔ x ∈ W) := by
  rcases mem_union.mp hx with a | b
  · simp [side,a,disjoint_left.mp apart a]
  · simp [side,b,disjoint_right.mp apart b]

theorem paired_data (apart : Disjoint U W) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count ((aCount)+(bCount)) p s.natAbs ≤ p)
    (cap : ∀ v ∈ U ∪ W, (G.deg v:ℝ) ≤ p/200)
    (signed : 100 * |signedLate p (aCount) (bCount) s| ≤ p) :
    ∃ (C : Type) (_ : Fintype C) (f : V → C) (F : Type) (_ : Fintype F)
      (H : Graph C F) (A B : Finset C) (z : C),
      2 ≤ Fintype.card C ∧
      (∀ e, G.a e ∈ U ∪ W → G.b e ∈ U ∪ W → f (G.a e) ≠ f (G.b e)) ∧
      Side.Paired H p p (sumAt G (U ∪ W) f) θ s A B z ∧
      (∀ x ∈ U ∪ W, (f x ∈ A ↔ x ∈ U) ∧ (f x ∈ B ↔ x ∈ W)) ∧
      A.card ≤ count ((aCount)+(bCount)) p s.natAbs ∧
      B.card ≤ count ((aCount)+(bCount)) p s.natAbs := by
  have big := count_lower ((aCount)+(bCount)) p s.natAbs
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨l,r⟩ := side_neighbors ((aCount)+(bCount)) p s
  obtain ⟨diff,_,mi⟩ := side_counts ((aCount)+(bCount)) p s
  obtain ⟨f,g,ok,ok'⟩ := paired_classes G univ (A := U) (B := W) pp le_rfl cap s
  have h := paired _ _ (weight_total G univ U f) (weight_total G univ W g)
    ok.1 ok'.1 even size signed pos tiny
  obtain ⟨F,inst,H,data⟩ := Side.paired_available (cut := p) h ok.1 ok'.1
    (by linarith only [pp]) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    size (by rw [Fintype.card_fin]; exact l) (by rw [Fintype.card_fin]; exact r)
    (by rw [Fintype.card_fin,Fintype.card_fin]; exact diff)
  refine ⟨_,inferInstance,fun v => some (side U f g v),F,inst,H,
    Side.leftSide _ _,Side.rightSide _ _,none,?_,
    side_sep G U f g apart (fun e => ok.2 e (mem_univ _))
      (fun e => ok'.2 e (mem_univ _)),?_,side_membership f g apart,?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  · rw [sumAt_some,side_load G U f g apart,sumAt_eq,sumAt_eq]
    exact data
  · rw [Side.left_card,Fintype.card_fin]
    exact l.2
  · rw [Side.right_card,Fintype.card_fin]
    exact r.2

theorem ready_paired (apart : Disjoint U W) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count ((aCount)+(bCount)) p s.natAbs ≤ p)
    (cap : ∀ v ∈ U ∪ W, (G.deg v:ℝ) ≤ p/200)
    (signed : 100 * |signedLate p (aCount) (bCount) s| ≤ p) :
    Ready G (U ∪ W) p θ := by
  obtain ⟨C,fin,f,F,inst,H,_,_,_,many,sep,data,_⟩ :=
    paired_data G apart even pos tiny size cap signed
  exact ⟨C,fin,f,many,sep,F,inst,H,data.model⟩

end
end MultiTotal.Replacement
