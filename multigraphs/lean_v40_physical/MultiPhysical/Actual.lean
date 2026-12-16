import MultiPhysical.Union
import MultiPhysical.Host

/-! Separate the actual names from the private pairs. We embed the
actual names in the expanded graph, preserving their endpoints under
projection and keeping them disjoint from the reserve. -/

namespace MultiTotal.Physical

open Finset
open scoped Classical
noncomputable section

variable {V E X F W : Type} {t : ℕ} (M : Fin t → Finset F)
    (D Z : Fin t → Finset (W × W))

def actualNames : Finset (Name M D Z) :=
  univ.filter fun e => ∃ c, ∃ a : ↥(M c), e = ⟨c,.inl a⟩

theorem actual_mem (c : Fin t) (e : ↥(M c)) :
    ⟨c,.inl e⟩ ∈ actualNames M D Z :=
  mem_filter.mpr ⟨mem_univ _,c,e,rfl⟩

def source (e : ↥(actualNames M D Z)) : Σ c, ↥(M c) :=
  let p := (mem_filter.mp e.property).2
  ⟨p.choose,p.choose_spec.choose⟩

theorem source_spec (e : ↥(actualNames M D Z)) :
    e.val = ⟨(source M D Z e).1,.inl (source M D Z e).2⟩ :=
  (mem_filter.mp e.property).2.choose_spec.choose_spec

variable [Fintype F] (H : Graph X F) (T : Finset X)
    (sub : ∀ c, M c ⊆ kept H T) (dis : Pairwise fun i j => Disjoint (M i) (M j))

def actualMap (E : Type) (sub : ∀ c, M c ⊆ kept H T)
    (dis : Pairwise fun i j => Disjoint (M i) (M j)) :
    ↥(actualNames M D Z) ↪ Edge H T E where
  toFun e := .inl ⟨(source M D Z e).2.val,sub _ (source M D Z e).2.property⟩
  inj' := by
    intro e f eq
    have same : (source M D Z e).2.val = (source M D Z f).2.val :=
      congrArg Subtype.val (Sum.inl.inj eq)
    apply Subtype.ext
    rw [source_spec M D Z e,source_spec M D Z f]
    generalize source M D Z e = z, source M D Z f = w at same ⊢
    obtain ⟨c,a⟩ := z
    obtain ⟨b,y⟩ := w
    change a.val = y.val at same
    have cb : c = b := by
      by_contra ne
      exact disjoint_left.mp (dis ne) a.property (same.symm ▸ y.property)
    subst b
    rw [show a = y from Subtype.ext same]

variable (G : Graph V E) (v : V ↪ ↥T) (J : Graph W F) (f : X → W)
    (nd : ∀ c x y, (x,y) ∈ D c → x ≠ y) (nz : ∀ c x y, (x,y) ∈ Z c → x ≠ y)

theorem endpoints (a : ∀ e, J.a e = f (H.a e)) (b : ∀ e, J.b e = f (H.b e)) :
    Expand.Names (hostGraph G H T v) (graph J M D Z nd nz) (fun x => f x.val)
      (actualNames M D Z) (actualMap M D Z H T E sub dis) := by
  constructor
  · intro e
    rw [source_spec M D Z e]
    exact a (source M D Z e).2.val
  · intro e
    rw [source_spec M D Z e]
    exact b (source M D Z e).2.val

theorem reserve_disjoint (O : Finset F) (avoid : ∀ c, Disjoint (M c) O) :
    Disjoint (univ.map (actualMap M D Z H T E sub dis)) (select H T E O) := by
  refine disjoint_left.mpr ?_
  intro e he mem
  obtain ⟨w,_,rfl⟩ := mem_map.mp he
  exact disjoint_left.mp (avoid _) (source M D Z w).2.property ((mem_select H T _ _).mp mem)

end
end MultiTotal.Physical
