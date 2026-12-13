import TotalColoring.Encounter

/-! The jumps of a positive route pair up exactly its internal
vertices. Listing both endpoints of each jump, in order, gives the
middle of the original list of vertices. -/

namespace TotalColoring.Oriented.System

open StoppedWalk

variable {V C : Type} {n : ℕ} {q : Trial V C n} {x y z : V}

def Jump (q : Trial V C n) (x y : V) : Prop :=
  ∃ i, sameEdge (q.2.2.2.2 i).1 (q.2.2.2.2 i).2 x y

theorem Jump.symm (h : Jump q x y) : Jump q y x := by
  obtain ⟨i, e⟩ := h
  exact ⟨i, e.elim (fun p => .inr p.symm) (fun p => .inl p.symm)⟩

private def middle : (m : ℕ) → Jumps V m → List V
  | 0, _ => []
  | m + 1, j => (j 0).1 :: (j 0).2 :: middle m (Fin.tail j)

private theorem vertices_middle (m : ℕ) (a b : V) (j : Jumps V m) :
    vertices m a b j = a :: (middle m j ++ [b]) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [vertices, middle, ih]; rfl

private def Uses {m : ℕ} (j : Jumps V m) (x y : V) : Prop :=
  ∃ i, sameEdge (j i).1 (j i).2 x y

private theorem uses_succ {m : ℕ} {j : Jumps V (m + 1)} :
    Uses j x y ↔ sameEdge (j 0).1 (j 0).2 x y ∨ Uses (Fin.tail j) x y :=
  Fin.exists_fin_succ

private theorem middle_mem {m : ℕ} (j : Jumps V m) (x : V) :
    x ∈ middle m j ↔ ∃ y, Uses j x y := by
  induction m with
  | zero => simp [middle, Uses]
  | succ m ih =>
    rw [middle, List.mem_cons, List.mem_cons, ih]
    simp only [uses_succ, sameEdge, exists_or]
    simp [or_assoc]

private theorem middle_pair {m : ℕ} {j : Jumps V m} (nd : (middle m j).Nodup)
    (e : Uses j x y) (f : Uses j x z) : x ≠ y ∧ y = z := by
  induction m with
  | zero =>
    obtain ⟨i, _⟩ := e
    exact Fin.elim0 i
  | succ m ih =>
    rw [middle, List.nodup_cons, List.mem_cons, List.nodup_cons] at nd
    have ne : (j 0).1 ≠ (j 0).2 := fun h => nd.1 (.inl h)
    have disjoint {u v : V} (first : sameEdge (j 0).1 (j 0).2 x u)
        (later : Uses (Fin.tail j) x v) : False := by
      have mem := (middle_mem _ _).mpr ⟨v, later⟩
      rcases first with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact nd.1 (.inr mem)
      · exact nd.2.1 mem
    rcases uses_succ.mp e with e | e <;> rcases uses_succ.mp f with f | f
    · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ne, f.elim (fun h => h.2.symm) (fun h => (ne h.1).elim)⟩
      · exact ⟨ne.symm, f.elim (fun h => (ne.symm h.1).elim) (fun h => h.2.symm)⟩
    · exact (disjoint e f).elim
    · exact (disjoint f e).elim
    · exact ih nd.2.2 e f

theorem Jump.visited [DecidableEq V] (h : Jump q x y) : x ∈ visits q := by
  rw [visits, List.mem_toFinset, vertices_middle, List.mem_cons, List.mem_append]
  exact .inr (.inl ((middle_mem _ _).mpr ⟨y, h⟩))

variable [Fintype V] [DecidableEq V] {S : Finset V} {T τ : ℝ} (D : System C S n T τ)

private theorem jump_middle (hp : 0 < full S D.weights q) :
    (middle (q.2.2.2.1.val + 2) q.2.2.2.2).Nodup := by
  have nd := (D.valid q hp).2.2
  rw [vertices_middle, List.nodup_cons, List.nodup_append] at nd
  exact nd.2.1

theorem jump_ne (hp : 0 < full S D.weights q) (ha : Jump q x y) : x ≠ y :=
  (middle_pair (D.jump_middle hp) ha ha).1

theorem jump_unique (hp : 0 < full S D.weights q) (ha : Jump q x y) (hb : Jump q x z) :
    y = z :=
  (middle_pair (D.jump_middle hp) ha hb).2

theorem jump_iff (hp : 0 < full S D.weights q) (x : V) :
    (∃ y, Jump q x y) ↔ x ∈ visits q ∧ x ≠ q.2.1 ∧ x ≠ q.2.2.1 := by
  have nd := (D.valid q hp).2.2
  rw [vertices_middle, List.nodup_cons, List.mem_append, List.nodup_append] at nd
  rw [visits, List.mem_toFinset, vertices_middle, List.mem_cons, List.mem_append,
    List.mem_singleton]
  refine (middle_mem q.2.2.2.2 x).symm.trans ?_
  constructor
  · intro hx
    exact ⟨.inr (.inl hx), fun eq => nd.1 (.inl (eq ▸ hx)),
      nd.2.2.2 x hx _ (List.mem_singleton.mpr rfl)⟩
  · rintro ⟨h, ha, hb⟩
    exact ((h.resolve_left ha).resolve_right hb)

end TotalColoring.Oriented.System
