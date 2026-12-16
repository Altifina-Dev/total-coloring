import MultiTotalNext.ProtectHost
import MultiTotalNext.RoundRestrict

/-! The reserve after the replacements in Lemma 7.6. Vertices outside
the high and receiving sets retain exactly the same reserve incidences.
The local loss estimate also applies inside any copy of a larger host. -/

namespace MultiTotal.Protect

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {W R F : Finset E}
    {H L : Finset V} {A : ↥H → Finset E} {d : ℕ} {u : ℝ}

theorem Replacements.off (h : Replacements G W R F H L A) {x : V}
    (hi : x ∉ H) (lo : x ∉ L) :
    G.star (R \ incoming H A) x = G.star R x := by
  ext e
  constructor
  · intro he
    exact G.mem_star.mpr ⟨(mem_sdiff.mp (G.mem_star.mp he).1).1,(G.mem_star.mp he).2⟩
  · intro he
    obtain ⟨he,inc⟩ := G.mem_star.mp he
    refine G.mem_star.mpr ⟨mem_sdiff.mpr ⟨he,?_⟩,inc⟩
    intro hit
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hit
    exact hi (((h.endpoint hv inc).resolve_right lo).symm ▸ v.property)

theorem Replacements.keep (h : Replacements G W R F H L A) :
    R ∩ F ⊆ R \ incoming H A := by
  intro e he
  obtain ⟨inR,inF⟩ := mem_inter.mp he
  exact mem_sdiff.mpr ⟨inR,fun ha => (mem_sdiff.mp (h.names ha)).2 inF⟩

theorem reserve_counts [Fintype E] {B T : Finset E} {σ : ℝ}
    (sub : T ⊆ R) (pos : 0 ≤ u) (small : 64*u ≤ 2*err d)
    (cost : ∀ x, ((G.star T x).card:ℝ) ≤ 64*u)
    (S : Finset V) (before : |count G R S - σ * count G B S| ≤ 23*err d*S.card) :
    |count G (R \ T) S - σ * count G B S| ≤ 24*err d*S.card := by
  have eq := count_sub G sub S
  have a : 0 ≤ count G T S := Nat.cast_nonneg _
  have b : 2*count G T S ≤ 2*err d*S.card := by
    refine (count_cap G T S (q := ⌊64*u⌋₊) (fun x _ => Nat.le_floor (cost x))).trans ?_
    exact mul_le_mul_of_nonneg_right ((Nat.floor_le (by positivity)).trans small)
      (Nat.cast_nonneg _)
  have e : 0 ≤ err d * S.card := by unfold err; positivity
  obtain ⟨lo,hi⟩ := abs_le.mp before
  exact abs_le.mpr ⟨by linarith only [lo,eq,b],by linarith only [hi,eq,a,e]⟩

structure ReserveEdit (G : Graph V E) (R F T : Finset E) (H L : Finset V) (u : ℝ) : Prop where
  names : T ⊆ R \ F
  keep : R ∩ F ⊆ R \ T
  cost : ∀ x, ((G.star T x).card:ℝ) ≤ 64*u
  away : ∀ x, x ∉ H → x ∉ L → G.star (R \ T) x = G.star R x

theorem Replacements.edit (h : Replacements G W R F H L A) {f : V → ℕ}
    (charge : ∀ x, (G.star F x).card ≤ f x)
    (fx : ∀ x, (f x:ℝ) ≤ 2*u)
    (arrive : ∀ x, (Replacements.receipts G H L A x:ℝ) ≤ 64*u) :
    ReserveEdit G R F (incoming H A) H L u := by
  refine ⟨h.names,h.keep,h.movement ?_ fx arrive,fun _ => h.off⟩
  intro x
  exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans (charge x)

end
end MultiTotal.Protect
