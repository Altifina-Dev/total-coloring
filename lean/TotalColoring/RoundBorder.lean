import TotalColoring.KempeEnds

/-! A connected region of a graph of maximum degree two has at most
two edges leaving it. Either endpoint of these edges can be used to
count the disjoint regions meeting the boundary. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

def border (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => ∃ y ∉ S, G.Adj x y

theorem mem_border {G : SimpleGraph V} {S : Finset V} {x : V} :
    x ∈ border G S ↔ x ∈ S ∧ ∃ y ∉ S, G.Adj x y := mem_filter

theorem border_hit (G : SimpleGraph V) {S U : Finset V}
    (conn : (G.induce (U : Set V)).Connected) (hit : ¬Disjoint S U) (out : ¬U ⊆ S) :
    ∃ x ∈ U, x ∈ border G S := by
  obtain ⟨x, hx, hu⟩ := Finset.not_disjoint_iff.mp hit
  by_contra no
  have along (a b : ↥(U : Set V)) (p : (G.induce (U : Set V)).Walk a b) :
      a.val ∈ S → b.val ∈ S := by
    induction p with
    | nil => exact id
    | @cons a b _ edge _ ih =>
      intro ha
      apply ih
      exact by_contra fun hb =>
        no ⟨a.val, a.property, mem_border.mpr ⟨ha, b.val, hb, edge⟩⟩
  apply out
  intro y hy
  obtain ⟨p⟩ := conn.preconnected ⟨x, hu⟩ ⟨y, hy⟩
  exact along _ _ p hx

omit [Fintype V] in
private theorem count_hits (A : Finset (Finset V)) (B : Finset V)
    (sep : ∀ U ∈ A, ∀ T ∈ A, U ≠ T → Disjoint U T)
    (hit : ∀ U ∈ A, ∃ x ∈ U, x ∈ B) : A.card ≤ B.card := by
  let pick (U : ↥A) := (hit U.val U.property).choose
  have spec (U : ↥A) : pick U ∈ U.val ∧ pick U ∈ B := (hit U.val U.property).choose_spec
  rw [← card_attach]
  refine card_le_card_of_injOn pick (fun U _ => (spec U).2) ?_
  intro U _ T _ eq
  apply Subtype.ext
  by_contra ne
  exact Finset.disjoint_left.mp (sep U.val U.property T.val T.property ne)
    (spec U).1 (eq.symm ▸ (spec T).1)

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ x, G.degree x ≤ 2) {S : Finset V}

include low

theorem leaving_le (conn : (G.induce (S : Set V)).Connected) :
    ∑ x ∈ S, (G.neighborFinset x \ S).card ≤ 2 := by
  let H := G.induce (S : Set V)
  have edges := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet] at edges
  have localBound (x : ↥(S : Set V)) :
      (G.neighborFinset x.val \ S).card + H.degree x ≤ 2 := by
    have inside : (H.neighborFinset x).image Subtype.val = G.neighborFinset x.val ∩ S := by
      ext y
      rw [mem_image, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(H.mem_neighborFinset _ _).mp hz, z.property⟩
      · rintro ⟨adj, hy⟩
        exact ⟨⟨y, hy⟩, (H.mem_neighborFinset _ _).mpr adj, rfl⟩
    have eq := congrArg Finset.card inside
    rw [card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree] at eq
    rw [eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
    exact low x.val
  have count := sum_le_sum (s := univ) (fun x _ => localBound x)
  rw [sum_add_distrib, H.sum_degrees_eq_twice_card_edges, sum_const, smul_eq_mul,
    card_univ] at count
  have size : Fintype.card ↥(S : Set V) ≤ H.edgeFinset.card + 1 := edges
  have total : (∑ x : ↥(S : Set V), (G.neighborFinset x.val \ S).card) ≤ 2 := by omega
  rw [sum_subtype (p := fun z => z ∈ (S : Set V)) (F := inferInstanceAs (Fintype (S : Set V)))
    S (fun _ => Iff.rfl) (fun x => (G.neighborFinset x \ S).card)]
  exact total

theorem border_le (conn : (G.induce (S : Set V)).Connected) : (border G S).card ≤ 2 := by
  refine le_trans ?_ (leaving_le G low conn)
  rw [border, card_filter]
  apply sum_le_sum
  intro x _
  split
  · rename_i h
    obtain ⟨y, hy, adj⟩ := h
    exact card_pos.mpr ⟨y, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, hy⟩⟩
  · exact Nat.zero_le _

theorem intersect_count (conn : (G.induce (S : Set V)).Connected) (A : Finset (Finset V))
    (sep : ∀ U ∈ A, ∀ T ∈ A, U ≠ T → Disjoint U T)
    (good : ∀ U ∈ A, (G.induce (U : Set V)).Connected ∧ ¬Disjoint S U ∧ ¬U ⊆ S) :
    A.card ≤ 2 := by
  refine le_trans (count_hits A _ sep ?_) (border_le G low conn)
  intro U hu
  obtain ⟨c, h, out⟩ := good U hu
  exact border_hit G c h out

theorem outer_count (conn : (G.induce (S : Set V)).Connected) (A : Finset (Finset V))
    (sep : ∀ U ∈ A, ∀ T ∈ A, U ≠ T → Disjoint U T)
    (good : ∀ U ∈ A, Disjoint S U ∧ ∃ x ∈ S, ∃ y ∈ U, G.Adj x y) :
    A.card ≤ 2 := by
  let B := S.biUnion fun x => G.neighborFinset x \ S
  have cap : B.card ≤ 2 := card_biUnion_le.trans (leaving_le G low conn)
  refine le_trans (count_hits A B sep ?_) cap
  intro U hu
  obtain ⟨dis, x, hx, y, hy, adj⟩ := good U hu
  exact ⟨y, hy, mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr
    ⟨(G.mem_neighborFinset _ _).mpr adj, fun hs => Finset.disjoint_left.mp dis hs hy⟩⟩⟩

end
end TotalColoring.Round
