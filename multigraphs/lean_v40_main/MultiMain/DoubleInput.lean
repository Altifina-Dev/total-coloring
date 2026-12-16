import MultiMain.DoubleInputPads
import MultiMain.Input

/-! Initial stage data for the two copies in odd degree. Boundary
names are available in both copies. Each side and its boundary levels
are tested in just the copy indicated by the block index. -/

namespace MultiTotal.Stage

open Finset Factor
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq V] {G : Graph V E} {T : Finset (Finset V)}
    {U : I → Finset E} {L Z : I → Finset V} {a : I → ℝ} {d N p : ℕ}

theorem whole_copy (L Z : I → Finset V) (b : Bool) (i : I) :
    whole (fun z : Bool × I => L z.2 ×ˢ {z.1})
      (fun z => Z z.2 ×ˢ {z.1}) (b,i) = whole L Z i ×ˢ {b} := by
  ext ⟨x,c⟩
  simp only [whole_eq,mem_union,mem_product,or_and_right]

theorem level_copy (G : Graph V E) (U : I → Finset E) (Y : Finset V)
    (b : Bool) (i : I) (j : ℕ) :
    level (Y ×ˢ {b}) (boundaryCounts (doubleHost G)
      (fun z : Bool × I => layers (U z.2) ∅) (b,i)) j =
      level Y (boundaryCounts G U i) j ×ˢ {b} := by
  ext ⟨x,c⟩
  simp [level,boundaryCounts,deg_layers,and_assoc,and_comm]
  intro _
  exact ⟨fun h => mem_filter.mpr h,fun h => mem_filter.mp h⟩

variable [Fintype V] [Fintype E]

theorem Input.doubled (info : Input G univ T U L Z a d N p) (mu : G.mu ≤ 2) :
    Input (doubleHost G) (layers univ ∅) (both T) (fun z : Bool × I => layers (U z.2) ∅)
      (fun z => L z.2 ×ˢ {z.1}) (fun z => Z z.2 ×ˢ {z.1}) (fun z => a z.2) d N p := by
  refine ⟨?_,((doubleHost G).spanning_mu _).trans (mu_doubleHost G mu),?_,
    info.pads.doubled,fun z => info.param z.2,?_,?_,?_,both_size info.size⟩
  · rintro ⟨x,b⟩
    rw [deg_layers]
    simpa using info.degree x
  · rintro z (⟨e,b⟩ | x) h
    · simp [layers]
    · simp [layers] at h
  · rintro ⟨b,i⟩
    rw [whole_copy,sum_product]
    simpa [deg_layers] using info.weight i
  · rintro ⟨b,i⟩
    rw [whole_copy,level_copy,card_product,card_singleton,mul_one]
    exact info.active i
  · rintro ⟨x,b⟩
    exact (both_few T x b).trans (info.few x)

end
end MultiTotal.Stage
