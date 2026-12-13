import TotalColoring.RoundDyadic
import TotalColoring.EdmondsUniform

/-! Initial lists for one stage. The common length may be any
sufficiently large power of two, even when the supports differ. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A : Finset (V × V)}

def Thin (F : SimpleGraph V) := ∀ x y z, F.Adj x y → F.Adj x z → y = z

def free (F : SimpleGraph V) (x : V) := ∀ y, ¬ F.Adj x y

def freq {m : ℕ} (p : Fin (2 ^ m) → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / 2 ^ m

def ListBounds (G : SimpleGraph V) (m : ℕ) (a b ε : ℝ) (M : Fin (2 ^ m) → SimpleGraph V) :=
  (∀ i, M i ≤ G ∧ Thin (M i)) ∧
  (∀ x y, G.Adj x y → |freq (m := m) (fun i => (M i).Adj x y) - a| ≤ ε) ∧
  ∀ x, |freq (m := m) (fun i => free (M i) x) - b| ≤ ε

def realize (G : SimpleGraph V) (M : Finset ↥A) := graphOf G (M.image Subtype.val)

theorem realize_iff (h : Orients G A) (M : Finset ↥A) (x y : V) :
    (realize G M).Adj x y ↔
      ∃ e ∈ M, e.val = (x, y) ∨ e.val = (y, x) := by
  have sub : M.image Subtype.val ⊆ A := by
    intro e he
    obtain ⟨f, _, rfl⟩ := mem_image.mp he
    exact f.property
  rw [realize, h.graphOf_adj sub, mem_image, mem_image]
  grind

theorem realize_arc (h : Orients G A) (M : Finset ↥A) (e : ↥A) :
    (realize G M).Adj e.val.1 e.val.2 ↔ e ∈ M := by
  rw [realize_iff h]
  constructor
  · rintro ⟨f, hf, eq | eq⟩
    · exact (show f = e from Subtype.ext eq) ▸ hf
    · exact False.elim (h.unique e.property (eq ▸ f.property))
  · exact fun he => ⟨e, he, Or.inl rfl⟩

theorem realize_at (h : Orients G A) (x : V) {e : ↥A} :
    e ∈ Edmonds.cross (fun f : ↥A => f.val.1) (fun f : ↥A => f.val.2) {x} ↔
      ∃ y, e.val = (x, y) ∨ e.val = (y, x) := by
  have ne : e.val.1 ≠ e.val.2 := ((h.edges _ _).mpr (Or.inl e.property)).ne
  simp only [Edmonds.mem_cross, mem_singleton, Prod.ext_iff]
  grind

theorem realize_thin (h : Orients G A) (M : Finset ↥A)
    (thin : Edmonds.Matching (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2) M) :
    Thin (realize G M) := by
  intro x y z a b
  obtain ⟨e, he, ey⟩ := (realize_iff h M x y).mp a
  obtain ⟨f, hf, fz⟩ := (realize_iff h M x z).mp b
  have eq := card_le_one.mp (thin x) e
    (mem_inter.mpr ⟨he, (realize_at h x).mpr ⟨y, ey⟩⟩)
    f (mem_inter.mpr ⟨hf, (realize_at h x).mpr ⟨z, fz⟩⟩)
  subst f
  grind

theorem free_iff (h : Orients G A) (M : Finset ↥A) (x : V) :
    free (realize G M) x ↔
    Edmonds.Miss (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2) M x := by
  simp only [free, realize_iff h, Edmonds.Miss, eq_empty_iff_forall_notMem,
    mem_inter, realize_at h]
  grind

theorem lists {a b ε : ℝ} (h : Orients G A)
    (dist : Edmonds.Uniform (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2) a b)
    (pos : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ M, ListBounds G m a b ε M := by
  obtain ⟨Ω, inst, p, f, nn, total, good, edges, miss⟩ := dist
  obtain ⟨n, ready⟩ := dyadic p nn total pos
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨g, active, close⟩ := ready m hm
  let M := fun i => realize G (f (g i))
  have edge (e : ↥A) :
      |freq (m := m) (fun i => (M i).Adj e.val.1 e.val.2) - a| ≤ ε := by
    have est := close (univ.filter fun i => e ∈ f i)
    rw [sum_filter, edges] at est
    simpa [freq, M, realize_arc h] using est
  refine ⟨M, fun i => ⟨graphOf_le G _, realize_thin h _ (good _ (active i))⟩, ?_, ?_⟩
  · intro x y adj
    rcases (h.edges x y).mp adj with mem | mem
    · exact edge ⟨(x, y), mem⟩
    · have eq : (fun i => (M i).Adj x y) = (fun i => (M i).Adj y x) :=
        funext fun i => propext ((M i).adj_comm x y)
      rw [eq]
      exact edge ⟨(y, x), mem⟩
  · intro x
    have est := close (univ.filter fun i =>
      Edmonds.Miss (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2) (f i) x)
    rw [sum_filter, miss] at est
    simpa [freq, M, free_iff h] using est

end
end TotalColoring.Round
