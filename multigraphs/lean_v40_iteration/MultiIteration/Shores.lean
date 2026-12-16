import MultiSwitch.CopySides
import MultiCopies.Padding

/-! The original shore conditions are retained on each copy.
Neither the new virtual slots nor later joins belong to the initial
set of names on which the incidence and volume bounds are measured. -/

namespace MultiTotal.Iteration

open Finset Division Layers
open scoped Classical

variable {V E F I J K C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [DecidableEq V] [DecidableEq E]

structure Shores (T : Frame P C) (L Z : I → Finset V) (w : I → ℝ) (N : ℕ) : Prop where
  left : ∀ i, L i ⊆ T.pad
  right : ∀ i, Z i ⊆ T.pad
  sepL : Pairwise fun i j => Disjoint (L i) (L j)
  sepZ : Pairwise fun i j => Disjoint (Z i) (Z j)
  sep : ∀ i j, Disjoint (L i) (Z j)
  size : ∀ i, 900*N*T.D ≤ (Z i).card
  high : ∀ i, (L i).card ≤ 1001*(N*T.D)
  order : ∀ i, (Z i).card ≤ (L i).card
  offset : ∀ i, ((L i).card:ℝ)-(Z i).card ≤ w i*T.D+2
  nonneg : ∀ i, 0 ≤ w i
  small : ∀ i, w i ≤ 1
  opp : ∀ i, Stage.Opposite G T.A (T.A \ T.virtual) (L i) (Z i)
  volume : ∀ i, ((∑ x ∈ L i ∪ Z i, (G.star (T.A \ T.virtual) x).card:ℕ):ℝ) ≤
    w i*(T.D:ℝ)^2+T.D
  cross : ∀ i, ∀ z ∈ Z i, ∀ e ∈ G.star (T.A ∩ T.virtual) z, G.other z e ∈ L i
  simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star (T.A ∩ T.virtual) z)

variable {T : Frame P C} {L Z : I → Finset V} {w : I → ℝ} {N : ℕ}

theorem Shores.sepUnion (s : Shores T L Z w N) :
    Pairwise fun i j => Disjoint (L i ∪ Z i) (L j ∪ Z j) := by
  intro i j ne
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨s.sepL ne,s.sep i j⟩,
      disjoint_union_right.mpr ⟨(s.sep j i).symm,s.sepZ ne⟩⟩

omit [DecidableEq V] in
private theorem separate (h : Pairwise fun i j => Disjoint (L i) (L j)) :
    Pairwise fun i j : K × I => Disjoint ((L i.2).map (put i.1)) ((L j.2).map (put j.1)) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ neq
  apply disjoint_left.mpr
  rintro ⟨u,x⟩ hi hj
  obtain ⟨a,xi⟩ := (mem_map_put (L i) k u x).mp hi
  obtain ⟨b,xj⟩ := (mem_map_put (L j) l u x).mp hj
  exact disjoint_left.mp (h (fun eq => neq (Prod.ext (a.symm.trans b) eq))) xi xj

theorem Shores.copy [Fintype K] [DecidableEq K] [DecidableEq F] (s : Shores T L Z w N)
    (H : Graph (K × V) F) (real : F → Prop) (lab : (K × V) → F → Fin p → Bool)
    (virt : Finset F) :
    Shores (frame T H real lab virt) (fun ki : K × I => (L ki.2).map (put ki.1))
      (fun ki => (Z ki.2).map (put ki.1)) (fun ki => w ki.2) N := by
  refine ⟨?_,?_,separate s.sepL,separate s.sepZ,?_,?_,?_,?_,?_,
    fun i => s.nonneg i.2,fun i => s.small i.2,?_,?_,?_,?_⟩
  · rintro ⟨k,i⟩ ⟨u,x⟩ hx
    exact mem_product.mpr ⟨mem_univ _,s.left i ((mem_map_put (L i) k u x).mp hx).2⟩
  · rintro ⟨k,i⟩ ⟨u,x⟩ hx
    exact mem_product.mpr ⟨mem_univ _,s.right i ((mem_map_put (Z i) k u x).mp hx).2⟩
  · rintro ⟨k,i⟩ ⟨l,j⟩
    apply disjoint_left.mpr
    rintro ⟨u,x⟩ hi hj
    exact disjoint_left.mp (s.sep i j) ((mem_map_put (L i) k u x).mp hi).2
      ((mem_map_put (Z j) l u x).mp hj).2
  · intro i
    rw [card_map]
    exact s.size i.2
  · intro i
    rw [card_map]
    exact s.high i.2
  · intro i
    rw [card_map,card_map]
    exact s.order i.2
  · intro i
    rw [card_map,card_map]
    exact s.offset i.2
  · intro i
    rw [frame_nonvirtual]
    exact Switch.copy_opposite H (s.opp i.2) i.1
  · intro i
    rw [frame_nonvirtual,Switch.copy_volume]
    exact s.volume i.2
  · rw [frame_virtual]
    exact Switch.copy_cross H s.cross
  · rw [frame_virtual]
    exact Switch.copy_simple H s.simple

end MultiTotal.Iteration
