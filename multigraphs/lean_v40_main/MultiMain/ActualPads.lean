import MultiMain.Pads
import MultiMain.ImbalanceHost

/-! Side conditions for the actual padded host before any erasures.
The base includes the port matching. Its short vertices are isolated,
so every name at a short vertex comes from the simple padding graph. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type}

theorem padSides_disjoint {X Z : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
    (A : ∀ i, (X i ⊕ Z i) ↪ V) (sep : Separate A) :
    Pairwise fun i j => Disjoint (padSide A i) (padSide A j) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ ne
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨x,hx,u⟩ := mem_map.mp hv
  obtain ⟨y,hy,w⟩ := mem_map.mp hw
  have same := sep i j x y (u.trans w.symm)
  subst j
  have eq := (A i).injective (u.trans w.symm)
  subst y
  have left : x.isLeft = b := (mem_filter.mp hx).2
  have right : x.isLeft = c := (mem_filter.mp hy).2
  exact ne (Prod.ext rfl (left.symm.trans right))

private theorem virtual_pair (K : SimpleGraph V) (x : V) (e : K.edgeSet)
    (inc : (simpleNames K).Inc x e) :
    s(x, (simpleNames K).other x e) = e.val := by
  rw [← simpleNames_pair K e, Sym2.eq_iff]
  unfold other
  split
  next h => exact .inl ⟨h.symm,rfl⟩
  next h => exact .inr ⟨(inc.resolve_left h).symm,rfl⟩

variable [Fintype V] [Fintype E]

theorem short_incidences (G : Graph V E) (K : SimpleGraph V) (L Z : Finset V)
    (iso : ∀ z ∈ Z, G.deg z = 0)
    (op : Opposite (G.overlay (simpleNames K)) univ
      (univ.filter fun e => e.isLeft) L Z) :
    let H := G.overlay (simpleNames K)
    (∀ z ∈ Z, ∀ e ∈ H.star univ z, H.other z e ∈ L) ∧
    (∀ z ∈ Z, Set.InjOn (H.other z) ↑(H.star univ z)) := by
  let H := G.overlay (simpleNames K)
  have no (x) (hx : x ∈ Z) (e : E) (he : Sum.inl e ∈ H.star univ x) : False := by
    have pos : 0 < G.deg x := card_pos.mpr
      ⟨e,G.mem_star.mpr ⟨mem_univ _,(H.mem_star.mp he).2⟩⟩
    exact (iso x hx).not_gt pos
  constructor
  · intro x hx e he
    have extra : e ∉ univ.filter (fun f : E ⊕ K.edgeSet => f.isLeft) := by
      rcases e with e | e
      · exact (no x hx e he).elim
      · simp
    have pair := op e (mem_univ _) extra
    have inc := (H.mem_star.mp he).2
    change H.other x e ∈ L
    unfold other
    split
    next h => exact pair.2.mp (h.symm ▸ hx)
    next h => exact pair.1.mpr ((inc.resolve_left h).symm ▸ hx)
  · rintro x hx (e | e) he (f | f) hf eq
    · exact (no x hx e he).elim
    · exact (no x hx e he).elim
    · exact (no x hx f hf).elim
    · change (simpleNames K).other x e = (simpleNames K).other x f at eq
      apply congrArg Sum.inr
      apply Subtype.ext
      rw [← virtual_pair K x e (H.mem_star.mp he).2,
        ← virtual_pair K x f (H.mem_star.mp hf).2,eq]

variable [Fintype I] (G : Graph V E) (P : Parts I V) {N d : ℕ}

omit [Fintype V] [Fintype I] in
theorem pad_short_size (r : Ready N d) (bounds : G.PadBounds P N d) (i : I) :
    900*N*d ≤ (padSide (G.padEmbed P N d) (i,false)).card := by
  have np : 1 ≤ N := by exact_mod_cast r.scale
  have small : G.padOffset P d i ≤ (N+2)*d :=
    (Nat.sub_le _ _).trans (bounds.size i)
  rw [(side_sizes (G.padEmbed P N d) i).2,Fintype.card_fin]
  apply Nat.le_sub_of_add_le
  apply (Nat.add_le_add_left small _).trans
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right d (by omega)

theorem actual_pads (J : G.PadGraphs P N d) {T : Finset (Finset (G.PadVertex P N d))}
    {a : I → ℝ} (r : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    (load : ∀ i, (G.partLoad P i : ℝ) ≤ a i * d ^ 2)
    (left : ∀ i, padSide (G.padEmbed P N d) (i,true) ∈ T)
    (right : ∀ i, padSide (G.padEmbed P N d) (i,false) ∈ T) :
    Pads (G.padHost P J) univ T (fun _ => univ.filter fun e => e.isLeft)
      (fun i => padSide (G.padEmbed P N d) (i,true))
      (fun i => padSide (G.padEmbed P N d) (i,false)) a d N := by
  let A := G.padEmbed P N d
  let K := TotalColoring.Host.join A J
  have sep := G.padEmbed_sep P N d
  have dis := padSides_disjoint A sep
  have diff (i) := pad_side_difference r bounds reg i (load i)
  have op (i) : Opposite (G.padHost P J) univ (univ.filter fun e => e.isLeft)
      (padSide A (i,true)) (padSide A (i,false)) :=
    padded_opposite A (G.nonvirtual P N d) J sep pads i
      (fun _ he hl => mem_filter.mpr ⟨he,hl⟩)
  have iso (i : I) (z) (hz : z ∈ padSide A (i,false)) : (G.nonvirtual P N d).deg z = 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    rcases x with x | w
    · cases (mem_filter.mp hx).2
    · exact G.nonvirtual_short P i w
  have short (i) := short_incidences (G.nonvirtual P N d) K
    (padSide A (i,true)) (padSide A (i,false)) (iso i) (op i)
  exact ⟨left,right,fun _ _ h => dis (fun eq => h (congrArg Prod.fst eq)),
    fun _ _ h => dis (fun eq => h (congrArg Prod.fst eq)),
    fun i j => dis (show (i,true) ≠ (j,false) by simp),
    fun i => (diff i).1,fun i => (diff i).2,pad_short_size G P r bounds,
    fun i => (short i).1,fun i => (short i).2,op⟩

end
end MultiTotal.Stage
