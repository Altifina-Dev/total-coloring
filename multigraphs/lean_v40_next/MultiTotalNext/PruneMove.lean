import MultiTotalNext.Prune
import MultiTotalNext.ProtectMove

/-! The hypotheses for pruning follow from the exchange accounting and
the virtual degrees. The incoming total is measured at undersized
vertices only, even when a block label is also used elsewhere. -/

namespace MultiTotal.Protect.Replacements

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] {G : Graph V E} {W R F : Finset E}
    {H L : Finset V} {A : ↥H → Finset E} {k : ℕ} {f : V → ℕ}

def receipts (G : Graph V E) (H L : Finset V) (A : ↥H → Finset E) (x : V) :=
  if x ∈ L then (G.star (incoming H A) x).card else 0

variable (h : Replacements G W R F H L A)

include h in
theorem excess_load (reg : ∀ x, (G.star W x).card = k) (block : V → I) (i : I) :
    load (excess G ((W \ F) ∪ incoming H A) k) block i ≤
      load (receipts G H L A) block i := by
  apply sum_le_sum
  intro y _
  have eq := h.equation y
  rw [reg y] at eq
  unfold excess receipts
  split
  · omega
  · next out =>
      have le := (h.outside out).trans_eq (reg y)
      omega

def pruning (block : V → I) (short : Finset V) (Z : Finset E)
    (reg : ∀ x, (G.star W x).card = k)
    (loss : ∀ x, lost G W F x ≤ f x)
    (untouched : ∀ x ∈ short, x ∉ L ∧ lost G W F x = 0)
    (keep : Z ⊆ W \ F)
    (target : ∀ x ∈ L, ∀ e ∈ G.star Z x,
      G.other x e ∈ short ∧ G.other x e ∉ H ∧ block (G.other x e) = block x)
    (simple : ∀ x ∈ L, Set.InjOn (G.other x) ↑(G.star Z x))
    (many : ∀ x ∈ L, load (receipts G H L A) block (block x) ≤ (G.star Z x).card) :
    PruneData I G ((W \ F) ∪ incoming H A) Z k f := by
  have src (x : V) (hx : 0 < excess G ((W \ F) ∪ incoming H A) k x) : x ∈ L := by
    by_contra outside
    have le := (h.outside outside).trans_eq (reg x)
    exact hx.ne' (Nat.sub_eq_zero_of_le le)
  refine ⟨block, (· ∈ short), (· ∈ H), (· ∈ L), keep.trans subset_union_left, ?_,
    fun x hx => (h.exact_high ⟨x, hx⟩).trans (reg x), ?_, src,
    fun x hx => target x (src x hx), fun x hx => simple x (src x hx), ?_⟩
  · intro x hx
    obtain ⟨out, none⟩ := untouched x hx
    have le := h.outside out
    have eq := h.equation x
    rw [reg x] at le eq
    omega
  · intro x
    have eq := h.equation x
    rw [reg x] at eq
    have := loss x
    omega
  · intro x hx
    exact (h.excess_load reg block _).trans (many x (src x hx))

end
end MultiTotal.Protect.Replacements
