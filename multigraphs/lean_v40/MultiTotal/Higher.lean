import MultiTotal.Extend
import MultiTotal.Peak
import MultiTotal.Contract
import MultiTotal.Augment
import MultiTotal.Assign
import MultiTotal.Restore

/-! Section 3. Contract one odd set maximizing surplus, then use induction
on the order. The induction hypothesis keeps the required density estimate
only on positive odd sets. It permits new parallel classes after contraction. -/

namespace MultiTotal

open Finset
open scoped Classical

theorem controlled_bound (gs : GoldbergSeymour) {d p r : ℕ}
    (hp : 4 ≤ p) (hr : r + 3 = d + p) :
    ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.delta ≤ d → G.Controlled r p → G.Total (d + p) := by
  suffices aux : ∀ n : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      Fintype.card V = n → G.delta ≤ d → G.Controlled r p → G.Total (d + p) from
    by intro V E _ _ G; exact aux _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ G hn hd hc
    by_cases sparse : G.Sparse r
    · have low := gs G r (by omega) sparse
      exact G.total_chi.mono (G.index_plus_three.trans (by omega))
    obtain ⟨S, peak⟩ := G.peak_of_not_sparse sparse
    obtain ⟨small, room, bd⟩ := peak.bounds hd hp hr hc
    obtain ⟨W, F, hW, hF, H, lt, dH, cH, lift⟩ :=
      G.contraction hd hc peak (by omega)
    obtain ⟨z, u, c, ext⟩ := lift _ (ih _ (lt.trans_eq hn) H rfl dH cH)
    obtain ⟨w, ass⟩ := G.assign ext peak.size small room
    have full := G.augment gs hd bd (q := d + p) (by omega)
      (peak.inner hd hp hr hc (Or.inl le_rfl)) (peak.apex hd (by omega) (by omega))
    have less (big : 2 * S.card ≤ (G.boundary S).card) :=
      G.augment gs hd bd (q := d + p - 1) (by omega)
        (peak.inner hd hp hr hc (Or.inr ⟨big, by omega⟩)) (peak.apex hd (by omega) (by omega))
    obtain ⟨a, ha⟩ := ass.realize ext full less
    exact ha.glue ext ass

/-- Theorem 1.4 from the edge-coloring theorem quoted as Theorem 2.2. -/
theorem theorem_1_4_of_gs (gs : GoldbergSeymour) : Theorem14 := by
  intro V E _ _ G
  let p := max 4 G.mu
  have hp : 4 ≤ p := le_max_left _ _
  exact (controlled_bound gs hp (r := G.delta + p - 3) (by omega) G le_rfl
    (G.controlled (le_max_right _ _) _)).chi_le

/-- The index range in which the extension theorem alone suffices. -/
theorem Graph.low_index {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (low : G.index + 3 ≤ G.delta + max 4 G.mu) : G.chi ≤ G.delta + max 4 G.mu :=
  G.index_plus_three.trans low

end MultiTotal
