import TotalColoring.FlowConflictEndpoint
import TotalColoring.FlowConflictUsage

/-! Section 7, Step 4. Partner probability for a fixed positive
transfer under the independent table of choices. -/

namespace TotalColoring.Flow.Table

open Finset StoppedWalk FlowChoice
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] {S : C → Finset V}
    [DecidableEq (Index S)] {n d : ℕ} (U : Table S n) {visit ins u : ℝ}

theorem conflict_cost (live : Finset V) (near : V → V → Prop)
    (hn : 0 < n) (un : 0 ≤ u) (vn : 0 ≤ visit) (jn : 0 ≤ ins)
    (clean : ∀ i a, 0 < U.law.atom i a → ∀ v ∈ Pick.tail a, v ∉ S i.1)
    (off : ∀ i a, 0 < U.law.atom i a → a.2 = none → a.1 ∉ live)
    (cap : U.EndCap u)
    (visits : ∀ c v, (∑ x ∈ S c, ∑ a : Pick V n,
      if v ∈ Pick.tail a then weight U.direct U.long c x a else 0) ≤ visit)
    (jumps : ∀ x y, (∑ c, ∑ v ∈ S c, ∑ a : Pick V n,
      if ∃ edge ∈ Pick.jumps v a, sameEdge x y edge.1 edge.2 then
        weight U.direct U.long c v a else 0) ≤ ins)
    (degree : ∀ x ∈ live, (live.filter (near x)).card ≤ d)
    (i : Index S) (a : Pick V n) (pos : 0 < U.law.atom i a) :
    ∑ j ∈ univ.erase i, chance U.law j (conflict live near i a j) ≤
      2 * n * visit + n * ins + (Fintype.card C + d : ℝ) * u := by
  let meets (j : Index S) (b : Pick V n) := i.1 = j.1 ∧ ∃ v ∈ Pick.tail a, v ∈ Pick.tail b
  let uses (j : Index S) (b : Pick V n) := ∃ e ∈ Pick.jumps i.2.val a,
    ∃ f ∈ Pick.jumps j.2.val b, sameEdge e.1 e.2 f.1 f.2
  let equal (_ : Index S) (b : Pick V n) := a.1 ∈ live ∧ b.1 ∈ live ∧ a.1 = b.1
  let close (j : Index S) (b : Pick V n) := i.1 = j.1 ∧ a.1 ∈ live ∧
    b.1 ∈ live ∧ near a.1 b.1
  let hit (j : Index S) (b : Pick V n) := meets j b ∨ uses j b ∨ equal j b ∨ close j b
  have sub (j : Index S) (ne : j ≠ i) (b : Pick V n) (hp : 0 < U.law.atom j b) :
      conflict live near i a j b → hit j b := by
    rintro (⟨same, v, left, right⟩ | others)
    · exact .inl ⟨same, v, meet_tails ne (clean i a pos) (clean j b hp) same v left right⟩
    · exact .inr others
  have endpoints : U.hitMass (fun j b => equal j b ∨ close j b) ≤
      (Fintype.card C + d : ℝ) * u := by
    rw [add_mul]
    exact (U.hitMass_or equal close).trans
      (add_le_add (U.shared_end_mass live off cap a)
        (U.adjacent_end_mass live off cap near un degree i a))
  rw [add_assoc]
  refine (U.partner_mono (conflict live near i a) hit i sub).trans ?_
  exact (U.hitMass_or meets _).trans
    (add_le_add (U.meet_mass hn vn visits i a) ((U.hitMass_or uses _).trans
      (add_le_add (U.jump_mass hn jn jumps i a) endpoints)))

end TotalColoring.Flow.Table
