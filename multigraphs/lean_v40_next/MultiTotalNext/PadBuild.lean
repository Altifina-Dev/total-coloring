import MultiTotalNext.PadHost
import MultiTotalNext.PadPorts
import MultiTotalNext.PadBase

/-!
## Simultaneous construction of the regular host

Start with the disjoint parts at the end of extraction. Delete exactly
the retained names, match the extra nonvirtual incidences, and attach
one padding graph per part. The leftmost summands are the original
vertices and the original surviving edge copies.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V) {d N : ℕ} {β : ℝ}

abbrev PadExtra (N d : ℕ) := (Σ i, G.PadBlank P N d i) ⊕ (Σ i, G.PadShort P N d i)
abbrev PadVertex (N d : ℕ) := V ⊕ G.PadEnd P d ⊕ G.PadExtra P N d
abbrev PadGraphs (N d : ℕ) := ∀ i, SimpleGraph (G.PadBlock P N d i)

def padPut (i : I) : G.PadBlock P N d i → G.PadVertex P N d
  | .inl (.inl x) => .inl x.val
  | .inl (.inr (.inl p)) => .inr (.inl ⟨i, p⟩)
  | .inl (.inr (.inr b)) => .inr (.inr (.inl ⟨i, b⟩))
  | .inr z => .inr (.inr (.inr ⟨i, z⟩))

def padEmbed (N d : ℕ) (i : I) : G.PadBlock P N d i ↪ G.PadVertex P N d where
  toFun := G.padPut P i
  inj' := by
    rintro ((x | p | b) | z) ((y | q | c) | w) <;> simp [padPut]

theorem padEmbed_sep (N d : ℕ) : Separate (G.padEmbed P N d) := by
  intro i j u v eq
  change G.padPut P i u = G.padPut P j v at eq
  rcases u with (x | p | b) | z <;> rcases v with (y | q | c) | w <;> simp [padPut] at eq
  · exact P.unique x.property (eq.symm ▸ y.property)
  · exact eq.1
  · exact eq.1
  · exact eq.1

theorem padExterior {v : G.PadVertex P N d} (h : ∀ i x, G.padEmbed P N d i x ≠ v) :
    ∃ x, v = .inl x ∧ P.exterior x := by
  rcases v with x | ⟨i, p⟩ | ⟨i, b⟩ | ⟨i, z⟩
  · exact ⟨x, rfl, fun i hx => h i (.inl (.inl ⟨x, hx⟩)) rfl⟩
  · exact (h i (.inl (.inr (.inl p))) rfl).elim
  · exact (h i (.inl (.inr (.inr b))) rfl).elim
  · exact (h i (.inr z) rfl).elim

abbrev nonvirtual (N d : ℕ) := G.padBase (G.keptEdges P) (G.padPeer P (d := d))
  (G.padPeer_involutive P) (G.padPeer_ne P) (G.PadExtra P N d)

abbrev padHost (J : G.PadGraphs P N d) :=
  (G.nonvirtual P N d).padded (G.padEmbed P N d) J

variable [Fintype V] [Fintype I]

theorem nonvirtual_long (i : I) (x : G.PadLong P N d i) :
    (G.nonvirtual P N d).deg (G.padEmbed P N d i (.inl x)) = G.padDemand P N d i x := by
  rcases x with x | p | b
  · exact G.padBase_orig _ _ _ _ _ _
  · exact G.padBase_port _ _ _ _ _ _
  · exact G.padBase_zero _ _ _ _ _

theorem nonvirtual_short (i : I) (z : G.PadShort P N d i) :
    (G.nonvirtual P N d).deg (G.padEmbed P N d i (.inr z)) = 0 :=
  G.padBase_zero _ _ _ _ _

theorem nonvirtual_out (reg : ∀ x, G.deg x = d) (v : G.PadVertex P N d)
    (out : ∀ i x, G.padEmbed P N d i x ≠ v) : (G.nonvirtual P N d).deg v = d := by
  obtain ⟨x, rfl, ext⟩ := G.padExterior P out
  rw [nonvirtual, G.padBase_orig, G.kept_exterior P ext]
  exact reg x

def OutsideGap (N d : ℕ) (β : ℝ) : Prop :=
  ∀ U : Finset V, U.card ≤ N * d → (∀ v ∈ U, P.exterior v) →
    2 * ((G.inside U).card : ℝ) ≤ (1 - β) * d * U.card

theorem nonvirtual_gap (gap : G.OutsideGap P N d β)
    (T : Finset (G.PadVertex P N d)) (sm : T.card ≤ N * d)
    (out : ∀ v ∈ T, ∀ i x, G.padEmbed P N d i x ≠ v) :
    2 * (((G.nonvirtual P N d).inside T).card : ℝ) ≤ (1 - β) * d * T.card := by
  have orig (v) (hv : v ∈ T) : ∃ x, v = .inl x := by
    obtain ⟨x, eq, _⟩ := G.padExterior P (out v hv)
    exact ⟨x, eq⟩
  have tr : T.toRight = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨x, eq⟩ := orig (.inr y) (mem_toRight.mp hy)
    exact Sum.inr_ne_inl eq
  have sz : T.toLeft.card = T.card := by
    simpa [tr] using (card_toLeft_add_card_toRight (u := T))
  have ext (x) (hx : x ∈ T.toLeft) : P.exterior x := by
    obtain ⟨v, eq, hv⟩ := G.padExterior P (out (.inl x) (mem_toLeft.mp hx))
    exact Sum.inl.inj eq ▸ hv
  have bound := gap T.toLeft (sz.trans_le sm) ext
  rw [sz] at bound
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (G.padBase_inside _ _ _ _ T orig)) (by norm_num)) bound

/-- Lemmas 6.4 and 6.5 together with the auxiliary matching, regularity
and multiplicity assertions between them. -/
theorem build_padHost (r : Ready N d) (reg : ∀ v, G.deg v = d) (hm : G.mu ≤ 2)
    (bounds : G.PadBounds P N d) (hb : β ≤ 1 / 2) (gap : G.OutsideGap P N d β) :
    ∃ J : G.PadGraphs P N d,
      (∀ i, PadSpec N d (G.padDemand P N d i) (J i)) ∧
      (∀ v, (G.padHost P J).deg v = d) ∧ (G.padHost P J).mu ≤ 2 ∧
      ∀ U : Finset (G.PadVertex P N d), U.card ≤ N * d →
        2 * (((G.padHost P J).inside U).card : ℝ) ≤ (1 - β) * d * U.card := by
  obtain ⟨J, pads⟩ := G.padBlocks P r reg bounds
  have sep := G.padEmbed_sep P N d
  have short := G.nonvirtual_short P (N := N) (d := d)
  have m : (G.nonvirtual P N d).mu ≤ 2 := G.padBase_mu _ _ _ _ hm
  refine ⟨J, pads, padded_deg _ _ _ sep pads (G.nonvirtual_long P) short (G.nonvirtual_out P reg),
    padded_mu _ _ _ m pads short, ?_⟩
  refine lemma_6_5 _ _ _ ((by decide : 1000 ≤ 10000).trans r.large) hb sep pads ?_
    (G.nonvirtual_gap P gap)
  intro i v
  cases v with
  | inl x =>
    rw [G.nonvirtual_long]
    exact G.padDemand_cap P reg bounds i x
  | inr z =>
    rw [short, Nat.cast_zero]
    positivity

end
end MultiTotal.Graph
