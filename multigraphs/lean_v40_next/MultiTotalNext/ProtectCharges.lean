import MultiTotalNext.ProtectMove
import MultiTotalNext.ProtectChoose

/-! Translate between the weights of edge selections and charges at vertices.
A shared boundary name selected from both sides counts twice in fees. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} (G : Graph V E)

def fees [Fintype I] (S : I → Finset E) (x : V) := ∑ i, (G.star (S i) x).card

theorem fees_bound [Fintype I] (W : Finset E) (S : I → Finset E) (x : V) :
    lost G W (univ.biUnion S) x ≤ fees G S x := by
  refine le_trans (card_le_card ?_) (card_biUnion_le (s := univ) (t := fun i => G.star (S i) x))
  intro e he
  obtain ⟨hit,inc⟩ := G.mem_star.mp he
  obtain ⟨i,hi,hie⟩ := mem_biUnion.mp (mem_inter.mp hit).2
  exact mem_biUnion.mpr ⟨i,hi,G.mem_star.mpr ⟨hie,inc⟩⟩

def ends (w : V → ℝ) (e : E) := w (G.a e) + w (G.b e)

variable [Fintype V]

theorem endpoints (s : Finset E) (w : V → ℝ) :
    ∑ e ∈ s, ends G w e = ∑ x, w x * (G.star s x).card := by
  have one (e : E) : ends G w e = ∑ x, if G.Inc x e then w x else 0 := by
    have eq : univ.filter (fun x => G.Inc x e) = {G.a e,G.b e} := by
      ext x
      simp [Graph.Inc,eq_comm]
    rw [← sum_filter,eq,sum_pair (G.ne e)]
    rfl
  simp_rw [one]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl

variable [Fintype I] (S : I → Finset E) (w : V → ℝ) (U : Finset I)

def reads : Prop := ∀ i, ∀ x, w x ≠ 0 → (G.star (S i) x).Nonempty → i ∈ U

omit [Fintype V] [Fintype I] in
theorem reads_sub {T : I → Finset E} (h : reads G S w U) (sub : ∀ i, T i ⊆ S i) :
    reads G T w U := by
  rintro i x a ⟨e,he⟩
  have b := G.mem_star.mp he
  exact h i x a ⟨e,G.mem_star.mpr ⟨sub i b.1,b.2⟩⟩

theorem tally (h : reads G S w U) :
    ∑ i ∈ U, ∑ e ∈ S i, ends G w e = ∑ x, w x * fees G S x := by
  simp_rw [endpoints,fees,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  refine sum_subset (subset_univ U) ?_
  intro i _ hi
  by_cases a : w x = 0
  · rw [a,zero_mul]
  have no := not_nonempty_iff_eq_empty.mp (mt (h i x a) hi)
  simp [no]

end
end MultiTotal.Protect
