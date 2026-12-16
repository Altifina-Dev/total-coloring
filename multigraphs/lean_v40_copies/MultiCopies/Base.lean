import MultiFactors.Frame

/-!
Each original edge name carries its copy index. The second summand
allows arbitrary additional names on the same vertices, with no
assumption on which copies they join.
-/

namespace MultiTotal.Layers

open Finset
open scoped Classical
noncomputable section

variable {V E K F : Type} (G : Graph V E) (H : Graph (K × V) F)

def graph : Graph (K × V) ((K × E) ⊕ F) where
  a := Sum.elim (fun p => (p.1,G.a p.2)) H.a
  b := Sum.elim (fun p => (p.1,G.b p.2)) H.b
  ne := by
    rintro (⟨i,e⟩ | f)
    · exact fun eq => G.ne e (congrArg Prod.snd eq)
    · exact H.ne f

def copies (K F : Type) [Fintype K] (A : Finset E) : Finset ((K × E) ⊕ F) :=
  (univ ×ˢ A).disjSum ∅

def edge (F : Type) (i : K) : E ↪ ((K × E) ⊕ F) :=
  ⟨fun e => .inl (i,e),fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

def put (i : K) : V ↪ K × V := ⟨fun x => (i,x),fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem edge_apply (F : Type) (i : K) (e : E) :
    edge F i e = Sum.inl (i,e) := rfl

@[simp] theorem put_apply (i : K) (x : V) : put i x = (i,x) := rfl

@[simp] theorem graph_a_inl (i : K) (e : E) :
    (graph G H).a (.inl (i,e)) = (i,G.a e) := rfl

@[simp] theorem graph_b_inl (i : K) (e : E) :
    (graph G H).b (.inl (i,e)) = (i,G.b e) := rfl

@[simp] theorem graph_a_inr (f : F) : (graph G H).a (.inr f) = H.a f := rfl

@[simp] theorem graph_b_inr (f : F) : (graph G H).b (.inr f) = H.b f := rfl

@[simp] theorem inc_inl (i : K) (x : V) (j : K) (e : E) :
    (graph G H).Inc (i,x) (.inl (j,e)) ↔ j = i ∧ G.Inc x e := by
  simp only [Graph.Inc,graph_a_inl,graph_b_inl,Prod.mk.injEq,and_or_left]

@[simp] theorem inc_inr (v : K × V) (f : F) :
    (graph G H).Inc v (.inr f) ↔ H.Inc v f := Iff.rfl

@[simp] theorem mem_map_put (S : Finset V) (i j : K) (x : V) :
    (j,x) ∈ S.map (put i) ↔ j = i ∧ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_map.mp h
    have same : (i,y) = (j,x) := eq
    cases same
    exact ⟨rfl,hy⟩
  · rintro ⟨rfl,h⟩
    exact mem_map.mpr ⟨x,h,rfl⟩

@[simp] theorem mem_map_edge (F : Type) (A : Finset E) (i j : K) (e : E) :
    Sum.inl (j,e) ∈ A.map (edge F i) ↔ j = i ∧ e ∈ A := by
  constructor
  · intro h
    obtain ⟨f,hf,eq⟩ := mem_map.mp h
    have same : (i,f) = (j,e) := Sum.inl.inj eq
    cases same
    exact ⟨rfl,hf⟩
  · rintro ⟨rfl,h⟩
    exact mem_map.mpr ⟨e,h,rfl⟩

@[simp] theorem inr_notMem_map_edge (A : Finset E) (i : K) (f : F) :
    Sum.inr f ∉ A.map (edge F i) := by simp [mem_map]

variable [Fintype K]

@[simp] theorem inl_mem_copies (F : Type) (A : Finset E) (i : K) (e : E) :
    Sum.inl (i,e) ∈ copies K F A ↔ e ∈ A := by simp [copies]

@[simp] theorem inr_notMem_copies (K : Type) [Fintype K] (A : Finset E) (f : F) :
    Sum.inr f ∉ copies K F A := by simp [copies]

theorem star_copies (A : Finset E) (i : K) (x : V) :
    (graph G H).star (copies K F A) (i,x) = (G.star A x).map (edge F i) := by
  ext e
  rcases e with ⟨j,e⟩ | f
  · rw [Graph.mem_star,inl_mem_copies,inc_inl,mem_map_edge,Graph.mem_star]
    exact and_left_comm
  · simp

end
end MultiTotal.Layers
