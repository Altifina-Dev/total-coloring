import MultiCopies.Plan

/-! Each lifted test is supported on just one copy among the old names.
Transporting the exact sets before counting preserves parallel names. -/

namespace MultiTotal.Layers

open Finset Division
open scoped Classical
noncomputable section

variable {V E K F J : Type} {G : Graph V E} {p : ℕ}

def copyTest (k : K) : CellTest V J → CellTest (K × V) (K × J)
  | .reps x => .reps (k,x)
  | .group x i => .group (k,x) (k,i)
  | .shore x i b => .shore (k,x) (k,i) b
  | .single x y => .single (k,x) (k,y)
  | .into x i => .into (k,x) (k,i)
  | .cut i => .cut (k,i)
  | .between i j => .between (k,i) (k,j)

variable [Fintype K] (P : Plan G J p) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool)

local notation "Q" => plan P H real lab

theorem plan_forward (k l : K) (t : CellTest V J) (x y : V) :
    (copyTest k t).forward (Q).X (Q).W (Q).cell (Q).side (l,x) (l,y) ↔
      l = k ∧ t.forward P.X P.W P.cell P.side x y := by
  have side (s : K) (z : V) : (Q).side (s,z) = P.side z := rfl
  cases t <;> by_cases eq : l = k <;>
    simp [copyTest,CellTest.forward,eq,side]

theorem plan_match (k l : K) (t : CellTest V J) (e : E) :
    cellMatch (graph G H) (Q).X (Q).W (Q).cell (Q).side (Q).realEdge (copyTest k t)
      (.inl (l,e)) ↔ l = k ∧ cellMatch G P.X P.W P.cell P.side P.realEdge t e := by
  have old : (Q).realEdge (.inl (l,e)) = P.realEdge e := rfl
  simp only [cellMatch,old,graph_a_inl,graph_b_inl,plan_forward]
  tauto

variable (A : Finset E) (k : K)

theorem plan_filter (t : CellTest V J) :
    (copies K F A).filter (cellMatch (graph G H) (Q).X (Q).W (Q).cell (Q).side
      (Q).realEdge (copyTest k t)) =
      (A.filter (cellMatch G P.X P.W P.cell P.side P.realEdge t)).map (edge F k) := by
  ext e
  rcases e with ⟨l,e⟩ | f
  · simp only [mem_filter,inl_mem_copies,plan_match,mem_map_edge]
    exact and_left_comm
  · simp

theorem plan_count (t : CellTest V J) :
    (Q).count (copies K F A) (copyTest k t) = P.count A t := by
  rw [Plan.count,plan_filter,card_map]
  rfl

theorem plan_reps (x : V) :
    (Q).count (copies K F A) (.reps (k,x)) = P.count A (.reps x) :=
  plan_count P H real lab A k (.reps x)

theorem plan_group (x : V) (i : J) :
    (Q).count (copies K F A) (.group (k,x) (k,i)) = P.count A (.group x i) :=
  plan_count P H real lab A k (.group x i)

theorem plan_into (x : V) (i : J) :
    (Q).count (copies K F A) (.into (k,x) (k,i)) = P.count A (.into x i) :=
  plan_count P H real lab A k (.into x i)

theorem plan_cl (x : V) (j : Fin p) :
    (Q).cl (copies K F A) (k,x) j = P.cl A x j := by
  have exact_set : ((graph G H).star (copies K F A) (k,x)).filter
      (fun e => (Q).lab (k,x) e j = true) =
      ((G.star A x).filter (fun e => P.lab x e j = true)).map (edge F k) := by
    rw [star_copies]
    ext e
    rcases e with ⟨l,e⟩ | f
    · simp only [mem_filter,mem_map_edge]
      exact and_assoc
    · simp
  rw [Plan.cl,exact_set,card_map]
  rfl

variable [DecidableEq E] [DecidableEq ((K × E) ⊕ F)]

theorem plan_bag_map (x : V) :
    (Q).bag (copies K F A) (k,x) = (P.bag A x).map (edge F k) := by
  ext e
  rcases e with ⟨l,e⟩ | f
  · have reserve : (Q).R = copies K F P.R := rfl
    have old : (Q).u (.inl (l,e)) = (l,P.u e) := rfl
    simp only [Plan.bag,Factor.row,Plan.saved,mem_filter,mem_inter,reserve,old,
      inl_mem_copies,mem_map_edge,Prod.mk.injEq]
    tauto
  · simp [Plan.bag,Factor.row,Plan.saved]

theorem plan_bag (x : V) :
    ((Q).bag (copies K F A) (k,x)).card = (P.bag A x).card := by
  rw [plan_bag_map,card_map]

end
end MultiTotal.Layers
