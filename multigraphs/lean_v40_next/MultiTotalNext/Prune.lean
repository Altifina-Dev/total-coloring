import MultiTotalNext.PruneChoice

/-! Lemma 7.6, Step 3 before copying. The data refer to the working
factor W immediately after the high-vertex replacements. L consists
only of working virtual names. A block can use a label outside the
padding graph index set for vertices outside all padding graphs. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} {G : Graph V E} {W L : Finset E} {k : ℕ} {f : V → ℕ}

def excess (G : Graph V E) (W : Finset E) (k : ℕ) (x : V) := (G.star W x).card - k

structure PruneData (I : Type) [Fintype V] (G : Graph V E) (W L : Finset E)
    (k : ℕ) (f : V → ℕ) where
  block : V → I
  short : V → Prop
  high : V → Prop
  undersized : V → Prop
  eligible : L ⊆ W
  exact_short : ∀ x, short x → (G.star W x).card = k
  exact_high : ∀ x, high x → (G.star W x).card = k
  floor : ∀ x, k ≤ (G.star W x).card + f x
  source : ∀ x, 0 < excess G W k x → undersized x
  target : ∀ x, 0 < excess G W k x → ∀ e ∈ G.star L x,
    short (G.other x e) ∧ ¬ high (G.other x e) ∧ block (G.other x e) = block x
  simple : ∀ x, 0 < excess G W k x → Set.InjOn (G.other x) ↑(G.star L x)
  many : ∀ x, 0 < excess G W k x →
    load (excess G W k) block (block x) ≤ (G.star L x).card

namespace PruneData

variable [Fintype V] (P : PruneData I G W L k f)

structure Pruned (R : Finset E) (T : Finset V) (q : V → ℕ) : Prop where
  removed : ∀ e ∈ R, ∃ x, P.undersized x ∧ G.Inc x e ∧ G.other x e ∈ T
  targets : ∀ x ∈ T, P.short x ∧ ¬ P.high x
  count : ∀ i, (T.filter fun x => P.block x = i).card = load (excess G W k) P.block i
  degree : ∀ x, (G.star R x).card = excess G W k x + if x ∈ T then 1 else 0
  reg : ∀ x, (G.star (W \ R) x).card + q x = k
  deficit : ∀ x, q x = if x ∈ T then 1 else k - (G.star W x).card
  zero : ∀ x, P.high x → q x = 0
  one : ∀ x ∈ T, q x = 1
  bound : ∀ x ∉ T, q x ≤ f x

omit [Fintype V] in
private theorem positive (p : UnitsAt (excess G W k)) : 0 < excess G W k p.1 :=
  Nat.zero_lt_of_lt p.2.isLt

variable [Fintype I]

theorem prune : ∃ R ⊆ L, ∃ T : Finset V, ∃ q : V → ℕ, P.Pruned R T q := by
  let a := excess G W k
  let pool (x : V) := (G.star L x).image (G.other x)
  have same (x : V) (hx : 0 < a x) (y : V) (hy : y ∈ pool x) : P.block y = P.block x := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact (P.target x hx e he).2.2
  have large (x : V) (hx : 0 < a x) : load a P.block (P.block x) ≤ (pool x).card := by
    unfold pool
    rw [card_image_of_injOn (P.simple x hx)]
    exact P.many x hx
  obtain ⟨z, inj, good⟩ := assign_targets a P.block pool same large
  have exists_name (p : UnitsAt a) : ∃ e ∈ G.star L p.1, G.other p.1 e = z p :=
    mem_image.mp (good p)
  choose name star opp using exists_name
  let R := univ.image name
  let T := univ.image z
  have sub : R ⊆ L := by
    intro e he
    obtain ⟨p, _, rfl⟩ := mem_image.mp he
    exact (G.mem_star.mp (star p)).1
  have dest (p : UnitsAt a) : P.short (z p) ∧ ¬ P.high (z p) ∧ P.block (z p) = P.block p.1 := by
    rw [← opp p]
    exact P.target p.1 (positive p) (name p) (star p)
  have targets (x : V) (hx : x ∈ T) : P.short x ∧ ¬ P.high x := by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    exact ⟨(dest p).1, (dest p).2.1⟩
  have no (x : V) (hx : x ∈ T) : a x = 0 := by
    unfold a excess
    rw [P.exact_short x (targets x hx).1, Nat.sub_self]
  have outside (p : UnitsAt a) : p.1 ∉ T := fun h =>
    (positive p).ne' (no p.1 h)
  have ends (x : V) (p : UnitsAt a) : G.Inc x (name p) ↔ x = p.1 ∨ x = z p := by
    have src := (G.mem_star.mp (star p)).2
    rw [← opp p]
    unfold Graph.other
    split <;> grind [Graph.Inc]
  have distinct : Function.Injective name := by
    intro p u eq
    have inc : G.Inc p.1 (name u) := eq ▸ (G.mem_star.mp (star p)).2
    rcases (ends p.1 u).mp inc with fst | alt
    · exact inj (by rw [← opp p, ← opp u, eq, fst])
    · exact (outside p (mem_image.mpr ⟨u, mem_univ u, alt.symm⟩)).elim
  have degree (x : V) : (G.star R x).card = a x + if x ∈ T then 1 else 0 := by
    rw [Graph.star, show R = univ.image name from rfl, filter_image, card_image_of_injective _ distinct]
    by_cases h : x ∈ T
    · obtain ⟨p, _, he⟩ := mem_image.mp h
      have eq : (univ.filter fun u => G.Inc x (name u)) = {p} := by
        ext u
        simp only [mem_filter, mem_univ, true_and, ends, mem_singleton]
        exact ⟨fun h' => h'.elim (fun e => (outside u (e ▸ h)).elim)
          (fun e => inj (e.symm.trans he.symm)), fun e => Or.inr (e.symm ▸ he.symm)⟩
      rw [eq, card_singleton, no x h, ite_eq_left h, zero_add]
    · have eq : (univ.filter fun u => G.Inc x (name u)) =
          univ.filter (fun u : UnitsAt a => u.1 ∈ ({x} : Finset V)) := by
        ext u
        have ne : x ≠ z u := fun e => h (mem_image.mpr ⟨u, mem_univ u, e.symm⟩)
        simp only [mem_filter, ends, ne, or_false, mem_singleton, eq_comm]
      rw [eq, units_count, sum_singleton, ite_eq_right h, add_zero]
  let q (x : V) := if x ∈ T then 1 else k - (G.star W x).card
  refine ⟨R, sub, T, q, ?_, targets, ?_, degree, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := mem_image.mp he
    exact ⟨p.1, P.source p.1 (positive p), (G.mem_star.mp (star p)).2,
      mem_image.mpr ⟨p, mem_univ _, (opp p).symm⟩⟩
  · intro i
    rw [show T = univ.image z from rfl, filter_image, card_image_of_injective _ inj]
    simp_rw [fun p => (dest p).2.2]
    exact load_eq a P.block i
  · intro x
    have split : (G.star (W \ R) x).card + (G.star R x).card = (G.star W x).card := by
      have part : G.star (W \ R) x = G.star W x \ G.star R x := by
        ext e
        simp only [G.mem_star, mem_sdiff]
        tauto
      rw [part]
      apply card_sdiff_add_card_eq_card
      exact filter_subset_filter _ (sub.trans P.eligible)
    rw [degree] at split
    unfold q
    by_cases hx : x ∈ T
    · rw [ite_eq_left hx, no x hx, zero_add, P.exact_short x (targets x hx).1] at split
      simpa only [ite_eq_left hx] using split
    · rw [ite_eq_right hx] at split ⊢
      unfold a excess at split
      omega
  · intro x hx
    have ne : x ∉ T := fun h => (targets x h).2 hx
    simp [q, ne, P.exact_high x hx]
  · intro x hx
    exact ite_eq_left hx
  · intro x hx
    unfold q
    rw [ite_eq_right hx]
    have := P.floor x
    omega

end PruneData

end
end MultiTotal.Protect
