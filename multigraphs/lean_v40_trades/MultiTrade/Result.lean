import MultiTrade.Supply
import MultiTrade.Effect

/-! Simultaneous exchanges in the last step of Theorem 5.6.
The index type lists precisely the cores for which an exchange is needed. -/

namespace MultiTotal.Trade

open Finset Bits
open scoped Classical
noncomputable section

variable {V E C L I : Type} [Fintype L] [Fintype C]
    {G : Graph V E} {M N : G.Painting (C ⊕ L)} {O : Finset V}
    {A B : I → Finset V} {s : I → ℤ} {m : I → ℝ} {x : I → V}
    {p d : ℕ} {θ γ η g : ℝ}

def discrepancy (M : G.Painting (C ⊕ L)) (A B : I → Finset V) (s : I → ℤ) (i : I) :=
  M.offset (A i) (B i) (s i)

def mass (f : C ⊕ L → ℤ) : ℝ := halfSum (early f) (finalPart f)

def bounds (f : C ⊕ L → ℤ) (d : ℕ) (m g : ℝ) : Prop :=
  BipBounds (early f) (finalPart f) d m g

def close (M N : G.Painting (C ⊕ L)) (S : Finset V) : Prop :=
  ∀ c, N.coverage S c ≤ M.coverage S c + 1 ∧ M.coverage S c ≤ N.coverage S c + 1

structure Result (M N : G.Painting (C ⊕ L)) (O : Finset V) (A B : I → Finset V)
    (s : I → ℤ) (m : I → ℝ) (p d : ℕ) (θ g : ℝ) : Prop where
  fixed : ∀ e c, N.color e = .inl c ↔ M.color e = .inl c
  exterior : ∀ v ∈ O, ∀ c, N.hit c v ↔ M.hit c v
  outside : ∀ S : Finset V, (∀ v ∈ S, ∀ i, v ∉ A i ∪ B i) →
    ∀ c, N.coverage S c = M.coverage S c
  sides : ∀ i, close M N (A i) ∧ close M N (B i)
  changed : ∀ i,
    let f := discrepancy N A B s i
    bounds f d (m i) g ∧ θ*p/2 ≤ mass f ∧ mass f < 3*θ*p ∧
      mass f = mass (discrepancy M A B s i) + 2*(⌊θ*p⌋₊:ℝ)

variable {P Q : I → Finset (C ⊕ L)} {σ : I → ((C ⊕ L) ≃ (C ⊕ L))}

omit [Fintype L] [Fintype C] in
theorem Switch.close_left (h : Switch G M O A B x P Q σ) (i : I) :
    close M h.painting (A i) := by
  intro c
  have eq := h.coverage_left i c
  split_ifs at eq <;> omega

theorem Switch.result (h : Switch G M O A B x P Q σ)
    (sc : Attach.Scale p d θ γ η) (pal : p + Fintype.card C = d + 2)
    (mp : ∀ i, 0 < m i) (gn : 0 ≤ g)
    (old : ∀ i, bounds (discrepancy M A B s i) d (m i) g)
    (low : ∀ i, mass (discrepancy M A B s i) < θ*p)
    (pairs : ∀ i, P i ⊆ late C L ∧ Q i ⊆ late C L ∧
      (P i).card = ⌊θ*p⌋₊ ∧ (Q i).card = ⌊θ*p⌋₊ ∧
      ∀ c ∈ P i ∪ Q i, discrepancy M A B s i c = 0) :
    Result M h.painting O A B s m p d θ g := by
  refine ⟨?_,fun _ hv => h.at_exterior hv,h.outside_coverage,
    fun i => ⟨h.close_left i,h.reverse.close_left i⟩,?_⟩
  · intro e c
    exact h.color_iff fun i _ =>
      ⟨fun a => not_late c ((pairs i).1 a),fun b => not_late c ((pairs i).2.1 b)⟩
  · intro i
    obtain ⟨lp,lq,cp,cq,zero⟩ := pairs i
    have ch : Effect (discrepancy M A B s i) (discrepancy h.painting A B s i) (P i) (Q i) :=
      h.effect i (s i) zero
    obtain ⟨after,lo,hi⟩ :=
      ch.bounds lp lq (h.swap i).dis cp cq (old i) sc pal (mp i) gn (low i)
    refine ⟨after,lo,hi,?_⟩
    have cnt := ch.count lp lq (h.swap i).dis
    rw [cp,cq,← two_mul] at cnt
    unfold mass
    rw [ch.before lp lq]
    have eq := halfSum_changes (early (discrepancy M A B s i))
      (f := finalPart (discrepancy M A B s i))
      (f' := finalPart (discrepancy h.painting A B s i)) (fun l => ch.change (.inr l))
    unfold finalPart at eq ⊢
    rw [cnt,Nat.cast_mul,Nat.cast_ofNat] at eq
    exact eq

variable [Fintype E]

theorem exchanges (M : G.Painting (C ⊕ L))
    (O : Finset V) (A B : I → Finset V) (x : I → V) (s : I → ℤ) (m : I → ℝ)
    (sc : Attach.Scale p d θ γ η) (pal : p + Fintype.card C = d + 2)
    (tiny : η ≤ θ*γ) (error : 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ η*d)
    (mp : ∀ i, 0 < m i) (gn : 0 ≤ g)
    (degree : ∀ y, G.deg y ≤ d) (mult : ∀ y z, (G.bundle y z).card ≤ 2)
    (apart : ∀ i, Disjoint (A i) (B i))
    (sep : Pairwise fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))
    (exterior : ∀ i, Disjoint O (A i ∪ B i)) (center : ∀ i, x i ∈ O)
    (high : ∀ i, (d:ℝ)/2 < G.edgeTo (A i ∪ B i) (x i))
    (supply : ∀ i, Supply G M (A i) (B i) (x i) p d θ γ η)
    (old : ∀ i, bounds (discrepancy M A B s i) d (m i) g)
    (low : ∀ i, mass (discrepancy M A B s i) < θ*p) :
    ∃ N, Result M N O A B s m p d θ g := by
  have select (i : I) :
      ∃ (P Q : Finset (C ⊕ L)) (σ : (C ⊕ L) ≃ (C ⊕ L)), Swap G M (A i) (B i) (x i) P Q σ ∧
        P ⊆ late C L ∧ Q ⊆ late C L ∧ P.card = ⌊θ*p⌋₊ ∧ Q.card = ⌊θ*p⌋₊ ∧
        ∀ c ∈ P ∪ Q, discrepancy M A B s i c = 0 := by
    have out := disjoint_left.mp (exterior i) (center i)
    have xa : x i ∉ A i := fun a => out (mem_union_left _ a)
    have xb : x i ∉ B i := fun b => out (mem_union_right _ b)
    exact ((supply i).pools (mult _) xa error).select sc tiny
      (discrepancy M A B s i) (low i) (apart i) xa xb
  choose P Q σ pair using select
  have h : Switch G M O A B x P Q σ :=
    ⟨apart,sep,exterior,center,centers_injective G _ _ degree sep high,fun i => (pair i).1⟩
  exact ⟨_,h.result sc pal mp gn old low (fun i => (pair i).2)⟩

end
end MultiTotal.Trade
