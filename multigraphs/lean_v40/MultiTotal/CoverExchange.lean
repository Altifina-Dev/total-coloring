import MultiTotal.Basic

/-!
# Exchanges for the covering lemma

The matching and the arcs partition a fixed set of edge names. An exchange
at an arc entering an uncovered vertex moves the arc into the matching and
reassigns the old matching edge, if present, to the same tail.
-/

namespace MultiTotal.Graph.Covering

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {H M R : Finset E}
  {T W Z : Finset V} {f : E → V}

/-- The two parts of the partition and the chosen tail of each arc. -/
structure Admissible (G : Graph V E) (H : Finset E) (T W : Finset V)
    (M R : Finset E) (f : E → V) : Prop where
  disj : Disjoint M R
  union : M ∪ R = H
  matching : G.Matching M
  avoids : G.Avoids M W
  inj : Set.InjOn f ↑R
  tail : ∀ e ∈ R, G.Inc (f e) e ∧ f e ∈ T

def Hit (G : Graph V E) (M : Finset E) (v : V) : Prop := ∃ e ∈ M, G.Inc v e

def hits (G : Graph V E) (M : Finset E) (Z : Finset V) : Finset V := Z.filter (Hit G M)

def Optimal (G : Graph V E) (H : Finset E) (T W Z : Finset V) (M : Finset E) : Prop :=
  ∀ N L g, Admissible G H T W N L g → (hits G N Z).card ≤ (hits G M Z).card

theorem ends {u v w : V} {e : E} (hu : G.Inc u e) (hv : G.Inc v e)
    (hne : u ≠ v) (hw : G.Inc w e) : w = u ∨ w = v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw <;>
    first | exact Or.inl (hw.symm.trans hu) | exact Or.inr (hw.symm.trans hv)
          | exact (hne (hu.symm.trans hv)).elim

/-- At every other vertex the old outgoing arc survives and the new matching
has no new incidence. -/
def Preserves (G : Graph V E) (M R : Finset E) (f : E → V)
    (N L : Finset E) (g : E → V) (w : V) : Prop :=
  (∀ a ∈ R, f a = w → a ∈ L ∧ g a = w) ∧ (∀ d ∈ N, G.Inc w d → d ∈ M)

theorem exchange (A : Admissible G H T W M R f)
    {u v : V} {e : E} (he : e ∈ R) (hu : f e = u) (hv : G.Inc v e)
    (huv : u ≠ v) (hw : Disjoint W (T ∪ Z)) (hz : v ∈ Z) (miss : ¬Hit G M v) :
    ∃ N L g, Admissible G H T W N L g ∧ Hit G N v ∧
      (∀ w, w ≠ u → w ≠ v → Preserves G M R f N L g w) ∧
      (∀ x, Hit G M x → ¬Hit G N x → x ≠ u ∧ ∃ d ∈ M, G.Inc u d ∧ G.Inc x d) := by
  obtain ⟨inc, hT⟩ := A.tail e he
  rw [hu] at inc hT
  let D := G.star M u
  let N := insert e (M \ D)
  let L := R.erase e ∪ D
  let g : E → V := fun d => if d ∈ D then u else f d
  have dmem {d} (hd : d ∈ D) : d ∈ M ∧ G.Inc u d := G.mem_star.mp hd
  have stay {a} (ha : a ∈ R) : g a = f a := by
    exact ite_eq_right fun h => disjoint_left.mp A.disj (dmem h).1 ha
  have diff {a} (ha : a ∈ R.erase e) : g a ≠ u := by
    obtain ⟨hne, ha⟩ := mem_erase.mp ha
    rw [stay ha]
    exact fun h => hne (A.inj ha he (h.trans hu.symm))
  have apart {w a} (hw' : G.Inc w e) (ha : a ∈ M \ D) (hia : G.Inc w a) : False := by
    obtain ⟨ham, han⟩ := mem_sdiff.mp ha
    rcases ends inc hv huv hw' with rfl | rfl
    · exact han (G.mem_star.mpr ⟨ham, hia⟩)
    · exact miss ⟨a, ham, hia⟩
  refine ⟨N, L, g, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨e, mem_insert_self _ _, hv⟩, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro a ha hb
    rcases mem_insert.mp ha with rfl | ha
    · rcases mem_union.mp hb with hb | hb
      · exact (mem_erase.mp hb).1 rfl
      · exact disjoint_left.mp A.disj (dmem hb).1 he
    · rcases mem_union.mp hb with hb | hb
      · exact disjoint_left.mp A.disj (mem_sdiff.mp ha).1 (mem_erase.mp hb).2
      · exact (mem_sdiff.mp ha).2 hb
  · rw [← A.union]
    ext a
    simp only [N, L, mem_insert, mem_sdiff, mem_union, mem_erase]
    constructor
    · rintro ((rfl | ha) | ha | ha)
      · exact Or.inr he
      · exact Or.inl ha.1
      · exact Or.inr ha.2
      · exact Or.inl (dmem ha).1
    · rintro (ha | ha)
      · by_cases h : a ∈ D
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr ⟨ha, h⟩)
      · by_cases h : a = e
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl ⟨h, ha⟩)
  · intro w
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, ia⟩ := G.mem_star.mp ha
    obtain ⟨hb, ib⟩ := G.mem_star.mp hb
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · exact (apart ia hb' ib).elim
    · exact (apart ib ha' ia).elim
    · exact card_le_one.mp (A.matching w) a (G.mem_star.mpr ⟨(mem_sdiff.mp ha').1, ia⟩)
        b (G.mem_star.mpr ⟨(mem_sdiff.mp hb').1, ib⟩)
  · intro a ha w iw
    rcases mem_insert.mp ha with rfl | ha
    · intro hw'
      apply disjoint_left.mp hw hw'
      rcases ends inc hv huv iw with rfl | rfl
      · exact mem_union_left _ hT
      · exact mem_union_right _ hz
    · exact A.avoids a (mem_sdiff.mp ha).1 w iw
  · intro a ha b hb eq
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · have h₁ := (mem_erase.mp ha).2
      have h₂ := (mem_erase.mp hb).2
      exact A.inj h₁ h₂ ((stay h₁).symm.trans (eq.trans (stay h₂)))
    · exact (diff ha (eq.trans (ite_eq_left hb))).elim
    · exact (diff hb (eq.symm.trans (ite_eq_left ha))).elim
    · exact card_le_one.mp (A.matching u) a ha b hb
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · rw [stay (mem_erase.mp ha).2]
      exact A.tail a (mem_erase.mp ha).2
    · rw [show g a = u from ite_eq_left ha]
      exact ⟨(dmem ha).2, hT⟩
  · intro w hwu hwv
    constructor
    · intro a ha h
      have hne : a ≠ e := fun eq => hwu (h.symm.trans ((congrArg f eq).trans hu))
      exact ⟨mem_union_left _ (mem_erase.mpr ⟨hne, ha⟩), (stay ha).trans h⟩
    · intro a ha iw
      rcases mem_insert.mp ha with rfl | ha
      · exact ((ends inc hv huv iw).elim hwu hwv).elim
      · exact (mem_sdiff.mp ha).1
  · rintro x ⟨d, hd, hx⟩ hn
    have hD : d ∈ D := by
      by_contra h
      exact hn ⟨d, mem_insert_of_mem (mem_sdiff.mpr ⟨hd, h⟩), hx⟩
    refine ⟨?_, d, hd, (dmem hD).2, hx⟩
    rintro rfl
    exact hn ⟨e, mem_insert_self _ _, inc⟩

end
end MultiTotal.Graph.Covering
