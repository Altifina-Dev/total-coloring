import MultiResidual.Allowed
import MultiRestore.Residual

/-! On live vertices the entire active star survives. Removing the
early matchings leaves one extra edge exactly when a color is missing. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem missing_cases {X F : Type} (H : Graph X F)
    {r : ℕ} {Y : Fin r → Finset F} {x : X} {paint : Option (Fin r)}
    (unique : ∀ c e, ¬(H.star (Y c) x).Nonempty → ¬(H.star (Y e) x).Nonempty → c = e)
    (label : ∀ c, paint = some c ↔ ¬(H.star (Y c) x).Nonempty) :
    Round.missed H Y x ≤ 1 ∧ (paint = none → Round.missed H Y x = 0) := by
  have missing (c : Fin r) (hc : H.star (Y c) x = ∅) : ¬(H.star (Y c) x).Nonempty :=
    fun h => h.ne_empty hc
  constructor
  · apply card_le_one.mpr
    intro c hc e he
    exact unique c e (missing c (mem_filter.mp hc).2) (missing e (mem_filter.mp he).2)
  · intro blank
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun c hc => ?_
    have eq := (label c).mpr (missing c (mem_filter.mp hc).2)
    rw [blank] at eq
    contradiction

private theorem remainder {X F : Type} [DecidableEq F] (H : Graph X F)
    {r p d : ℕ} {Y : Fin r → Finset F} {R : Finset F} {x : X} {paint : Option (Fin r)}
    (full : (H.star R x).card = d) (sub : ∀ c, Y c ⊆ R)
    (matchings : ∀ c, H.Matching (Y c))
    (separate : Pairwise fun i j => Disjoint (Y i) (Y j))
    (unique : ∀ c e, ¬(H.star (Y c) x).Nonempty → ¬(H.star (Y e) x).Nonempty → c = e)
    (label : ∀ c, paint = some c ↔ ¬(H.star (Y c) x).Nonempty)
    (pal : r + p = d + 2) (hp : 2 ≤ p) :
    (H.star (R \ univ.biUnion Y) x).card ≤ p - 1 ∧
    (paint = none → (H.star (R \ univ.biUnion Y) x).card = p - 2) := by
  have all : univ.biUnion Y ⊆ R := by
    intro e he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    exact sub c hc
  have total := Factor.star_sub H all x
  rw [full] at total
  have hits := Restore.hit_count matchings separate x
  obtain ⟨one,zero⟩ := missing_cases H unique label
  constructor
  · omega
  · intro blank
    specialize zero blank
    omega

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    {d N r p : ℕ} (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)

local notation "H" => expanded C G Q
local notation "T" => vertices C G N d
local notation "S" => live C G N d
local notation "D₀" => activeGraph C G Q

theorem full_degree (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : ↥T) (hx : x ∈ S) :
    ((H).star (reserved C G Q univ) x).card = d := by
  rw [star_card G (D₀) T (orig C G N d)]
  have eq : (D₀).star (keepSet (D₀) T univ) x.val = (D₀).star univ x.val := by
    ext e
    rw [Graph.mem_star,Graph.mem_star,mem_keepSet]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,stays Q pads x hx e h.2⟩,h.2⟩⟩
  rw [eq]
  exact ((G.padHost C.pads Q).spanning_deg _ _).trans
    ((C.support G Q reg).degree x.val ((mem_live C G N d x).mp hx).2)

variable [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]

theorem live_degree (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    {Y : Fin r → Finset (H).EdgeType} {paint : ↥T → Option (Fin r)}
    (sub : ∀ c, Y c ⊆ reserved C G Q univ)
    (matchings : ∀ c, (H).Matching (Y c))
    (separate : Pairwise fun i j => Disjoint (Y i) (Y j))
    (unique : ∀ x ∈ S, ∀ c e, ¬((H).star (Y c) x).Nonempty →
      ¬((H).star (Y e) x).Nonempty → c = e)
    (label : ∀ x ∈ S, ∀ c, paint x = some c ↔ ¬((H).star (Y c) x).Nonempty)
    (pal : r + p = d + 2) (hp : 2 ≤ p) (x : ↥T) (hx : x ∈ S) :
    ((H).star (left C G Q Y) x).card ≤ p - 1 ∧
      (paint x = none → ((H).star (left C G Q Y) x).card = p - 2) :=
  remainder (H) (full_degree C G Q reg pads x hx) sub matchings separate
    (unique x hx) (label x hx) pal hp

end
end MultiTotal.Residual
