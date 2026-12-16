import MultiMain.SharpFactors
import MultiMain.Prior

/-! The sharper split before any exceptional test sets are specified.
In the odd case a Boolean test on labels is lifted to the artificial
joins by applying exactly that test to their assigned label. -/

namespace MultiTotal.Factor

open Finset TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq I] {G : Graph V E}
    {lab : V → E → I} {j : ℕ}

def SharpCopy (G : Graph V E) (R : Finset E) (lab : V → E → I) (j : ℕ) : Prop :=
  ∀ q x b, |(classCount G (flag lab q) R x b : ℝ) -
    share j * classCount G (flag lab q) univ x b| ≤ 6

theorem Sharp.single {R : Finset E} (s : Sharp G univ R lab j) : SharpCopy G R lab j :=
  fun q x b => (s.abs q x b).trans (by norm_num)

variable [Fintype V] [DecidableEq V] [DecidableEq E]

theorem Sharp.layer {A R : Finset (DoubleEdge V E)} {a : I}
    (s : Sharp (doubleHost G) A R (copyLab lab a) j)
    (copies : Copies (doubleHost G) Prod.snd A (layers univ ∅)) (sub : R ⊆ A)
    (hj : 2 ≤ j) (i : Bool) : SharpCopy G (layerPart R i) lab j := by
  intro q x b
  obtain ⟨pos,small⟩ := share_small hj
  have eq : flag (copyLab (V := V) lab a) q =
      copyLab (flag lab q) (decide (a = q)) := by
    funext y e
    rcases e with ⟨e,k⟩ | v <;> rfl
  have part := copies.local_copy (doubleHost G) Prod.snd i
  have near := part.classes (doubleHost G) sub pos.le small (s.abs q)
    (x,i) (mem_filter.mpr ⟨mem_univ _,rfl⟩) b
  have full := layer_class G (lab := flag lab q) (a := decide (a = q))
    (layers univ ∅) i x b
  rw [inter_self, layer_full] at full
  rw [eq, layer_class, full] at near
  exact near

end
end MultiTotal.Factor

namespace MultiTotal.Protect

open Finset Factor TotalColoring.Host
open scoped Classical
noncomputable section

theorem sharp_prior (τ : ℝ) (j N : ℕ) (hj : 2 ≤ j) (np : 0 < N)
    (β : ℝ) (bp : 0 < β) (le : β ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E C : Type} [Fintype V] [Fintype E]
      [DecidableEq V] [DecidableEq E] [Fintype C] {X Z : C → Type}
      [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
      (G : Graph V E) (emb : ∀ i, (X i ⊕ Z i) ↪ V)
      (lab : V → E → PadClasses.Label τ),
      (∀ x, G.deg x = d) → G.mu ≤ 2 → G.HostGap d N β →
      Separate emb → (∀ i, Fintype.card (X i ⊕ Z i) ≤ 2001*N*d) →
      ∃ s : Prior G emb lab N d j β, ∀ i, SharpCopy G (s.reserve i) lab j := by
  obtain ⟨B,choose⟩ := sharp_factors (PadClasses.Label τ) j hj β N bp le (Nat.cast_pos.mpr np)
  obtain ⟨C,del⟩ := Graph.pad_deletions N np β bp
  refine ⟨max 1 (max B C),?_⟩
  intro d hd V E I _ _ _ _ _ X Z _ _ G emb lab reg mu gap sep size
  obtain ⟨dp,big⟩ := max_le_iff.mp hd
  obtain ⟨db,dc⟩ := max_le_iff.mp big
  have cap : ((N*d:ℕ):ℝ) ≤ (N:ℝ)*d := (Nat.cast_mul _ _).le
  rcases Nat.even_or_odd d with he | ho
  · have init : Initial G univ d (N*d) β := by
      intro S hs
      rw [Factor.count,inter_univ]
      exact (gap S hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
    obtain ⟨R,H,k,h,full,s⟩ := choose d db G univ lab reg he le_rfl (Nat.le_succ _) cap init
    exact ⟨.even he R H k h full (full.on_original G),fun _ => s.single⟩
  · obtain ⟨M,B',Y,deleted⟩ := del d dc G emb reg mu gap sep size
    have regular := regular_layers G reg deleted.degree
    have copies := copies_layers G deleted.degree
    have even : Even (d-1) := by
      obtain ⟨m,hm⟩ := ho
      exact ⟨m,by omega⟩
    obtain ⟨R,H,k,h,full,s⟩ := choose d db (doubleHost G) _ (copyLab lab (false,none))
      regular even (by omega) (by omega) cap (initial_layers G deleted.degree gap)
    exact ⟨.odd ho M B' Y R H k h deleted (mu_doubleHost G mu) regular copies full
      (full.on_layer G copies dp hj), fun i => s.layer copies full.jump hj i⟩

end
end MultiTotal.Protect
