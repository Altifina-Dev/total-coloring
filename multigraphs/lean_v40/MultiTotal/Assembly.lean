import MultiTotal.AssemblyCore

/-! Section 5.6. Complete all retained cores simultaneously. The graph need
not be regular for this step, and the number of cores is unrestricted. -/

namespace MultiTotal

open Finset
open scoped Classical

variable {V E : Type} {G : Graph V E} {q : ℕ}

namespace RetainedCore

theorem Colored.congr {C : RetainedCore G q} {f d : E → ℕ} (h : C.Colored f)
    (eq : ∀ e ∈ C.edges, d e = f e) : C.Colored d := by
  refine ⟨?_, fun e he => (eq e he).symm ▸ h.range e he, ?_⟩
  · intro v e he e' he' same
    rw [eq e (G.mem_star.mp he).1, eq e' (G.mem_star.mp he').1] at same
    exact h.proper v he he' same
  · intro x
    rw [← h.exact_colors x]
    exact image_congr fun e he => eq e (G.mem_star.mp he).1

end RetainedCore

/-- All vertices are colored. Exactly the edges of the retained graphs
are left uncolored. Each of their palettes avoids the vertex color and
all incident edge colors already in use at the vertex. -/
structure CoreAssembly (G : Graph V E) (q : ℕ) where
  vertex : V → ℕ
  edge : E → ℕ
  exterior : Finset E
  vertices : G.Vertices q vertex
  proper : G.Proper exterior edge
  valid : ∀ e ∈ exterior, edge e < q ∧ ∀ v, G.Inc v e → edge e ≠ vertex v
  I : Type
  core : I → RetainedCore G q
  disjoint : ∀ i j x, x ∈ (core i).vertices → x ∈ (core j).vertices → i = j
  partition : ∀ e, e ∉ exterior ↔ ∃ i, e ∈ (core i).edges
  free : ∀ i (x : ↥(core i).vertices) a, a ∈ ((core i).palette x).image Fin.val →
    a ≠ vertex x.val ∧ ∀ e ∈ exterior, G.Inc x.val e → a ≠ edge e

namespace CoreAssembly

variable (A : CoreAssembly G q)

/-- A shared pair of constants for every scale, applied to each actual core. -/
def Ready (lists : Theorem24) : Prop :=
  ∀ i, ∃ r : CoreScale, (A.core i).Ready lists r

variable [Fintype E]

/-- The vertex function in the total coloring is the one supplied in A. -/
structure Completion (d : E → ℕ) : Prop where
  vertices : G.Vertices q A.vertex
  proper : G.Proper univ d
  valid : ∀ e, d e < q ∧ ∀ v, G.Inc v e → d e ≠ A.vertex v
  fixed : ∀ e ∈ A.exterior, d e = A.edge e
  retained : ∀ i, (A.core i).Colored d

theorem assemble (f : A.I → E → ℕ) (hf : ∀ i, (A.core i).Colored (f i)) :
    ∃ d : E → ℕ, A.Completion d := by
  let d (e : E) := if h : e ∈ A.exterior then A.edge e else f ((A.partition e).mp h).choose e
  have fixed (e : E) (he : e ∈ A.exterior) : d e = A.edge e := by simp [d, he]
  have inside (i : A.I) : (A.core i).Colored d := by
    refine (hf i).congr ?_
    intro e he
    have hu := (A.partition e).mpr ⟨i, he⟩
    unfold d
    split
    · contradiction
    · rename_i h
      let owner := ((A.partition e).mp h).choose
      have own : e ∈ (A.core owner).edges := ((A.partition e).mp h).choose_spec
      have eq := A.disjoint owner i (G.a e) ((A.core owner).left e own) ((A.core i).left e he)
      exact congrArg (fun j => f j e) eq
  have safe (v : V) (e : E) (he : e ∉ A.exterior) (hv : G.Inc v e) :
      d e < q ∧ d e ≠ A.vertex v ∧ ∀ e' ∈ A.exterior, G.Inc v e' → d e ≠ d e' := by
    obtain ⟨i, hi⟩ := (A.partition e).mp he
    let x : ↥(A.core i).vertices := ⟨v, (A.core i).vertex_of_inc hi hv⟩
    have mem : d e ∈ ((A.core i).palette x).image Fin.val := by
      rw [← (inside i).exact_colors x]
      exact mem_image.mpr ⟨e, G.mem_star.mpr ⟨hi, hv⟩, rfl⟩
    obtain ⟨vert, ext⟩ := A.free i x _ mem
    refine ⟨(inside i).range e hi, vert, fun e' he' hv' => ?_⟩
    rw [fixed e' he']
    exact ext e' he' hv'
  refine ⟨d, A.vertices, ?_, ?_, fixed, inside⟩
  · intro v e he e' he' same
    have hv := (G.mem_star.mp he).2
    have hv' := (G.mem_star.mp he').2
    by_cases h : e ∈ A.exterior
    · by_cases h' : e' ∈ A.exterior
      · rw [fixed e h, fixed e' h'] at same
        exact A.proper v (G.mem_star.mpr ⟨h, hv⟩) (G.mem_star.mpr ⟨h', hv'⟩) same
      · exact ((safe v e' h' hv').2.2 e h hv same.symm).elim
    by_cases h' : e' ∈ A.exterior
    · exact ((safe v e h hv).2.2 e' h' hv' same).elim
    obtain ⟨i, hi⟩ := (A.partition e).mp h
    obtain ⟨j, hj⟩ := (A.partition e').mp h'
    have eq := A.disjoint i j v ((A.core i).vertex_of_inc hi hv)
      ((A.core j).vertex_of_inc hj hv')
    subst j
    exact (inside i).proper v (G.mem_star.mpr ⟨hi, hv⟩) (G.mem_star.mpr ⟨hj, hv'⟩) same
  · intro e
    by_cases h : e ∈ A.exterior
    · rw [fixed e h]
      exact A.valid e h
    exact ⟨(safe _ e h (Or.inl rfl)).1, fun v hv => (safe v e h hv).2.1⟩

/-- Apply Theorem 2.4 independently on the cores, preserving every
prescribed vertex color and every exterior edge color. -/
theorem complete (lists : Theorem24) (hq : 0 < q) (ready : A.Ready lists) :
    ∃ d : E → ℕ, A.Completion d := by
  have local_colors (i : A.I) : ∃ f : E → ℕ, (A.core i).Colored f := by
    obtain ⟨r, hr⟩ := ready i
    exact (A.core i).on_host ((A.core i).realize lists hq hr)
  choose f hf using local_colors
  exact A.assemble f hf

theorem total (lists : Theorem24) (hq : 0 < q) (ready : A.Ready lists) : G.Total q := by
  obtain ⟨d, hd⟩ := A.complete lists hq ready
  exact ⟨A.vertex, d, hd.vertices, hd.proper, hd.valid⟩

theorem chi_le [Fintype V] (lists : Theorem24) (hq : 0 < q) (ready : A.Ready lists) :
    G.chi ≤ q :=
  (A.total lists hq ready).chi_le

end CoreAssembly
end MultiTotal
