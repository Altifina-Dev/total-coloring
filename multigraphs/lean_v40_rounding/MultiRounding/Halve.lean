import MultiRounding.Join
import MultiRounding.Drop

/-! Delete sites to bound the component sizes, then choose the signs
for all tests on the remaining names. The integer cost of deletion
depends only on the exponent of the incidence bound. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

def HalfAt (d p μ : ℕ) :=
  ∀ {I V E : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (M N : I → Finset E) (k : ℕ) (X : Finset V)
    (T : Finset (Finset V)) (W : Finset (Finset E)),
    0 < k → (∀ i, G.Matching (M i)) → (∀ i, G.Matching (N i)) →
    2 * Fintype.card I ≤ d →
    (∀ x ∈ X, ∀ y ∈ X, load (tower G M) (tower G N) x y ≤ μ*k) →
    (∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) →
    (∀ S ∈ lifted I T, losses (tower G M) S + losses (tower G N) S ≤ 2000 * d) →
    (∀ x, (W.filter fun R => x ∈ scope G R).card ≤ d ^ p) →
    (∀ R ∈ W, ∀ i, (M i ∩ R).card ≤ 1) → (∀ R ∈ W, ∀ i, (N i ∩ R).card ≤ 1) →
    (∀ S ∈ T, 3 * S.card ≤ d ^ 2) → (∀ R ∈ W, 3 * (scope G R).card ≤ d ^ 2) →
    (∀ x, {x} ∈ T) →
    ∃ J : I → Finset E, (∀ i, J i ⊆ M i ∪ N i ∧ G.Matching (J i)) ∧
      (∀ S ∈ lifted I T, |2 * losses (tower G J) S -
        (losses (tower G M) S + losses (tower G N) S)| ≤ 2 * (err d + cost (p+1))) ∧
      (∀ R ∈ W, |2 * usage J R - (usage M R + usage N R)| ≤ 2 * (err d + cost (p+1))) ∧
      ∀ S ⊆ X, |2 * volume (tower G J) S - volume (tower G M) S - volume (tower G N) S| ≤
        (Real.sqrt (2*d) + Real.sqrt (S.card * (k * err d)) + 2 * cost (p+1)) * S.card

theorem halving (p μ : ℕ) (mp : 1 ≤ μ) :
    ∃ D : ℕ, ∀ d ≥ D, HalfAt d p μ := by
  obtain ⟨D, sparse⟩ := cut (p+1)
  obtain ⟨D', join⟩ := Rounding.joining p μ mp
  refine ⟨max (max D D') (max 6 (cost (p+1))), ?_⟩
  intro d hd I V E _ _ _ _ _ G M N k X T W pos hm hn count entry few cap readers am an small shortR singles
  obtain ⟨de, limit⟩ := max_le_iff.mp hd
  obtain ⟨six, low⟩ := max_le_iff.mp limit
  have enough : (cost (p+1) : ℝ) ≤ d := by exact_mod_cast low
  let A := tower G M
  let B := tower G N
  have ha := tower_thin G M hm
  have hb := tower_thin G N hn
  let allT := T ∪ W.image (scope G)
  have size (S) (hs : S ∈ allT) : 3 * S.card ≤ d ^ 2 := by
    rcases mem_union.mp hs with h | h
    · exact small S h
    obtain ⟨R,hr,rfl⟩ := mem_image.mp h
    exact shortR R hr
  have capT := add_tests T W (scope G) (by omega : 2 ≤ d) few readers
  obtain ⟨U, hit, bounds⟩ := sparse d (le_max_left _ _ |>.trans de) (chain A B)
    (chain_low A B ha hb) (lifted I allT) (lifted_size count allT size) (lifted_few I allT capT)
  have vertex (S) (hs : S ∈ lifted I T) : (S ∩ near (chain A B) U).card ≤ cost (p+1) := by
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
    exact hit _ (mem_image_of_mem (layers I) (mem_union_left _ hr))
  let M' := eraseSites G M U
  let N' := eraseSites G N U
  let F := tower G M'
  let H := tower G N'
  have eqF : F = dropSites A U := tower_eraseSites G M U
  have eqH : H = dropSites B U := tower_eraseSites G N U
  have sub : chain F H ≤ chain A B := by
    rw [eqF,eqH]
    exact sup_le_sup (fun _ _ h => h.1) (fun _ _ h => h.1)
  have short : ∀ c : (chain F H).ConnectedComponent,
      (univ.filter fun z => mark F H z = c).card ≤ d ^ 9 := by
    rw [eqF,eqH]
    intro c
    refine (drop_size A B U (show 1 ≤ 6 * d ^ 8 by
      have := Nat.one_le_pow 8 d (by omega)
      omega) bounds c).trans ?_
    rw [show 9 = 8 + 1 by rfl, pow_succ, mul_comm 6]
    exact Nat.mul_le_mul_left _ six
  have smaller (x) (hx : x ∈ X) (y) (hy : y ∈ X) : load F H x y ≤ μ*k := by
    refine le_trans (card_le_card ?_) (entry x hx y hy)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp hi).2⟩
  have extra (S) (hs : S ∈ lifted I T) :
      0 ≤ losses F S + losses H S - (losses A S + losses B S) ∧
      losses F S + losses H S - (losses A S + losses B S) ≤ 2 * cost (p+1) := by
    have e := drop_losses A B U S
    have g := drop_losses B A U S
    rw [show chain B A = chain A B from sup_comm _ _] at g
    have h := (Nat.cast_le (α := ℝ)).mpr (vertex S hs)
    rw [eqF,eqH]
    constructor <;> linarith only [e.1, e.2, g.1, g.2, h]
  have budget (S) (hs : S ∈ lifted I T) : losses F S + losses H S ≤ 2002 * d := by
    linarith only [(extra S hs).2, enough, cap S hs]
  obtain ⟨J, good, miss, used, vol⟩ :=
    join d ((le_max_right _ _).trans de) G M' N' k X (lifted I T) W pos
      (eraseSites_matching G M U hm) (eraseSites_matching G N U hn) count smaller
      (lifted_few I T few) budget readers
      (fun R hr i => (card_le_card (inter_subset_inter (eraseSites_sub G M U i)
        (Subset.refl R))).trans (am R hr i))
      (fun R hr i => (card_le_card (inter_subset_inter (eraseSites_sub G N U i)
        (Subset.refl R))).trans (an R hr i)) short
  refine ⟨J, fun i => ⟨(good i).1.trans (union_subset_union
    (eraseSites_sub G M U i) (eraseSites_sub G N U i)), (good i).2⟩, ?_, ?_, ?_⟩
  · intro S hs
    have e := extra S hs
    have z := abs_le.mp (miss S hs)
    apply abs_le.mpr
    constructor <;> linarith only [e.1, e.2, z.1, z.2, Nat.cast_nonneg (α := ℝ) (cost (p+1))]
  · intro R hr
    have e := drop_usage G M (chain A B) le_sup_left U R (am R hr)
    have g := drop_usage G N (chain A B) le_sup_right U R (an R hr)
    have h := (Nat.cast_le (α := ℝ)).mpr (hit _ (mem_image_of_mem (layers I)
      (mem_union_right T (mem_image_of_mem (scope G) hr))))
    have z := abs_le.mp (used R hr)
    apply abs_le.mpr
    constructor <;> linarith only [e.1,e.2,g.1,g.2,h,z.1,z.2]
  · intro S hs
    have single (x : V) := vertex _ (mem_image_of_mem (layers I) (singles x))
    have va := abs_le.mp (volume_loss A (chain A B) U ha le_sup_left single S)
    have vb := abs_le.mp (volume_loss B (chain A B) U hb le_sup_right single S)
    have old := vol S hs
    unfold M' N' at old
    rw [tower_eraseSites,tower_eraseSites] at old
    apply abs_le.mpr
    constructor <;> linarith only [va.1, va.2, vb.1, vb.2, (abs_le.mp old).1, (abs_le.mp old).2]

end
end MultiTotal.Rounding
