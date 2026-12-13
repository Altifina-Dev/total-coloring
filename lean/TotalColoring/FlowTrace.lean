import TotalColoring.FlowLoadsPick

/-! The transfer jumps form disjoint pairs, with only the final
vertex unpaired on an ordinary path. We use the ordered list of
jump ends as in SwitchJump, now with the initial jump included. -/

namespace TotalColoring.Flow.Pick

open StoppedWalk Finset

variable {V : Type} {n : ℕ} {a : Pick V n} {x y z u v w : V}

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

variable [DecidableEq V]

def jump (x : V) (a : Pick V n) (u v : V) := ∃ e ∈ jumps x a, sameEdge e.1 e.2 u v

theorem jump_flip (h : jump x a u v) : jump x a v u := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.elim (fun p => .inr p.symm) (fun p => .inl p.symm)⟩

theorem jump_none :
    jump x ((y,none) : Pick V n) u v ↔ sameEdge x y u v := by simp [jump,jumps]

theorem jump_some (r : PairRoute V n) :
    jump x (y,some r) u v ↔ sameEdge x r.2.1 u v ∨
      ∃ i, sameEdge (r.2.2 i).1 (r.2.2 i).2 u v := by simp [jump,jumps]

private theorem split_trace (x : V) (a : Pick V n) :
    ∃ (m : ℕ) (j : Jumps V m) (t : List V),
      x :: tail a = middle m j ++ t ∧ (∀ u v, jump x a u v ↔ Uses j u v) ∧
        t = if a.2.isSome then [a.1] else [] := by
  obtain ⟨b,_|r⟩ := a
  · refine ⟨1,fun _ => (x,b),[],rfl,?_,rfl⟩
    intro u v
    rw [jump_none]
    simp [Uses]
  · let j : Jumps V (r.1.val + 1) := Fin.cons (x,r.2.1) r.2.2
    have fst : j 0 = (x,r.2.1) := by simp [j]
    have rest : Fin.tail j = r.2.2 := by ext i <;> simp [Fin.tail,j]
    refine ⟨_,j,[b],?_,?_,rfl⟩
    · simp [tail,vertices_middle,middle,fst,rest]
    · intro u v
      rw [jump_some, uses_succ, fst, rest]
      rfl

theorem jump_mem (h : jump x a u v) : u ∈ x :: tail a := by
  obtain ⟨m,j,t,eq,edge,_⟩ := split_trace x a
  rw [eq]
  exact List.mem_append.mpr (.inl ((middle_mem _ _).mpr ⟨v,(edge u v).mp h⟩))

theorem jump_unique (nd : (x :: tail a).Nodup) (h : jump x a u v) (k : jump x a u w) :
    v = w := by
  obtain ⟨m,j,t,eq,edge,_⟩ := split_trace x a
  rw [eq,List.nodup_append] at nd
  exact (middle_pair nd.1 ((edge u v).mp h) ((edge u w).mp k)).2

omit [DecidableEq V] in
theorem end_mem (x : V) (a : Pick V n) : a.1 ∈ x :: tail a := by
  obtain ⟨b,_|r⟩ := a
  · simp [tail]
  simp [tail,vertices_middle]

theorem jump_iff (nd : (x :: tail a).Nodup) (hu : u ∈ x :: tail a) :
    (∃ v, jump x a u v) ↔ ¬ (a.2.isSome ∧ u = a.1) := by
  obtain ⟨m,j,t,eq,edge,ht⟩ := split_trace x a
  rw [eq,List.nodup_append] at nd
  rw [eq,List.mem_append] at hu
  have last : u ∈ t ↔ a.2.isSome ∧ u = a.1 := by
    rw [ht]
    by_cases some : a.2.isSome <;> simp [some]
  constructor
  · rintro ⟨v,hv⟩ hit
    exact nd.2.2 _ ((middle_mem _ _).mpr ⟨v,(edge u v).mp hv⟩)
      _ (last.mpr hit) rfl
  intro no
  obtain ⟨v,hv⟩ := (middle_mem _ _).mp (hu.resolve_right (mt last.mp no))
  exact ⟨v,(edge u v).mpr hv⟩

private theorem pair_sum {m : ℕ} (j : Jumps V m) (t : List V) (f : V → ℝ)
    (nd : (middle m j ++ t).Nodup) (cancel : ∀ i, f (j i).1 + f (j i).2 = 0) :
    ∑ y ∈ (middle m j ++ t).toFinset, f y = ∑ y ∈ t.toFinset, f y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [middle,List.cons_append,List.cons_append,List.nodup_cons,List.nodup_cons] at nd
    rw [middle,List.cons_append,List.cons_append,List.toFinset_cons,
      sum_insert (mt List.mem_toFinset.mp nd.1), List.toFinset_cons,
      sum_insert (mt List.mem_toFinset.mp nd.2.1), ← add_assoc, cancel 0, zero_add]
    exact ih _ nd.2.2 (fun i => cancel i.succ)

theorem jump_sum (nd : (x :: tail a).Nodup) (f : V → ℝ)
    (cancel : ∀ u v, jump x a u v → f u + f v = 0) :
    ∑ y ∈ (x :: tail a).toFinset, f y = if a.2.isSome then f a.1 else 0 := by
  obtain ⟨m,j,t,eq,edge,ht⟩ := split_trace x a
  rw [eq] at nd ⊢
  rw [pair_sum j t f nd (fun i => cancel _ _ ((edge _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩)),ht]
  split <;> simp

end TotalColoring.Flow.Pick
