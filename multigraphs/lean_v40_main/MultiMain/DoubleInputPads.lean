import MultiMain.Pads
import MultiTotalNext.RoundDouble

/-! Copying the original pad incidences and tests before the first
restoration in odd degree. Only the horizontal names are original.
The test at a vertex is charged to its own layer. -/

namespace MultiTotal.Stage

open Finset Factor
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq V] {T : Finset (Finset V)} {Y : Finset V}

def both (T : Finset (Finset V)) : Finset (Finset (V × Bool)) :=
  (univ : Finset Bool).biUnion fun i => T.image fun Y => Y ×ˢ ({i} : Finset Bool)

theorem mem_both (h : Y ∈ T) (b : Bool) : Y ×ˢ {b} ∈ both T :=
  mem_biUnion.mpr ⟨b,mem_univ _,mem_image.mpr ⟨Y,h,rfl⟩⟩

theorem both_few (T : Finset (Finset V)) (x : V) (b : Bool) :
    ((both T).filter fun Y => (x,b) ∈ Y).card ≤ (T.filter fun Y => x ∈ Y).card := by
  have sub : ((both T).filter fun Y => (x,b) ∈ Y) ⊆
      (T.filter fun Y => x ∈ Y).image (fun Y => Y ×ˢ ({b} : Finset Bool)) := by
    intro W hw
    obtain ⟨hit,hx⟩ := mem_filter.mp hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hit
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨inY,hb⟩ := mem_product.mp hx
    have eq : b = i := mem_singleton.mp hb
    exact mem_image.mpr ⟨Y,mem_filter.mpr ⟨hy,inY⟩,by rw [eq]⟩
  exact (card_le_card sub).trans card_image_le

theorem both_size {n : ℕ} (size : ∀ Y ∈ T, Y.card ≤ n) :
    ∀ W ∈ both T, W.card ≤ n := by
  intro W hw
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hi
  simpa using size Y hy

omit [DecidableEq V] in
private theorem separate_side {L Z : Finset V} (h : Disjoint L Z) (i j : Bool) :
    Disjoint (L ×ˢ {i}) (Z ×ˢ {j}) :=
  disjoint_left.mpr fun _ x y => disjoint_left.mp h (mem_product.mp x).1 (mem_product.mp y).1

omit [DecidableEq V] in
private theorem separate_layers {L : I → Finset V} (h : Pairwise fun i j => Disjoint (L i) (L j)) :
    Pairwise fun i j : Bool × I => Disjoint (L i.2 ×ˢ {i.1}) (L j.2 ×ˢ {j.1}) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ ne
  by_cases same : i = j
  · refine disjoint_left.mpr ?_
    rintro ⟨x,k⟩ u v
    have e : k = b := mem_singleton.mp (mem_product.mp u).2
    have f : k = c := mem_singleton.mp (mem_product.mp v).2
    exact ne (Prod.ext (e.symm.trans f) same)
  · exact separate_side (h same) b c

omit [DecidableEq V] in
private theorem horizontal_name (G : Graph V E) (D : Finset E) (x : V) (i : Bool)
    (p : DoubleEdge V E) (hp : p ∈ (doubleHost G).star (layers D ∅) (x,i)) :
    ∃ e ∈ G.star D x, p = .inl (e,i) := by
  obtain ⟨hit,inc⟩ := (doubleHost G).mem_star.mp hp
  rcases p with ⟨e,j⟩ | v
  · obtain ⟨a,rfl⟩ := (inc_layer G x i j e).mp inc
    exact ⟨e,G.mem_star.mpr ⟨by simpa [layers] using hit,a⟩,rfl⟩
  · simp [layers] at hit

omit [DecidableEq V] in
private theorem horizontal_other (G : Graph V E) (x : V) (i : Bool) (e : E) :
    (doubleHost G).other (x,i) (.inl (e,i)) = (G.other x e,i) := by
  by_cases a : G.a e = x <;> simp [Graph.other,doubleHost,a]

variable {G : Graph V E} {D : Finset E} {U : I → Finset E} {L Z : I → Finset V}
    {a : I → ℝ} {d N : ℕ}

theorem Pads.doubled (g : Pads G D T U L Z a d N) :
    Pads (doubleHost G) (layers D ∅) (both T) (fun z : Bool × I => layers (U z.2) ∅)
      (fun z => L z.2 ×ˢ {z.1}) (fun z => Z z.2 ×ˢ {z.1}) (fun z => a z.2) d N := by
  refine ⟨fun z => mem_both (g.left z.2) z.1,fun z => mem_both (g.right z.2) z.1,
    separate_layers g.sepL,separate_layers g.sepZ,
    fun i j => separate_side (g.sep i.2 j.2) i.1 j.1,?_,?_,?_,?_,?_,?_⟩
  · intro z
    simpa using g.order z.2
  · intro z
    simpa using g.offset z.2
  · intro z
    simpa using g.size z.2
  · rintro ⟨b,i⟩ ⟨x,c⟩ hx e he
    obtain ⟨a,hc⟩ := mem_product.mp hx
    obtain ⟨y,hy,rfl⟩ := horizontal_name G D x c e he
    rw [horizontal_other]
    exact mem_product.mpr ⟨g.cross i x a y hy,hc⟩
  · rintro ⟨b,i⟩ ⟨x,c⟩ hx e he f hf eq
    obtain ⟨y,hy,rfl⟩ := horizontal_name G D x c e he
    obtain ⟨z,hz,rfl⟩ := horizontal_name G D x c f hf
    rw [horizontal_other,horizontal_other] at eq
    have same := g.simple i x (mem_product.mp hx).1 hy hz (congrArg Prod.fst eq)
    rw [same]
  · rintro ⟨b,i⟩ (⟨e,c⟩ | x) he out
    · have h : e ∈ D := by simpa [layers] using he
      have n : e ∉ U i := by simpa [layers] using out
      have op := g.opposite i e h n
      simp only [doubleHost,Sum.elim_inl,mem_product,op.1,op.2,and_true]
    · simp [layers] at he

variable [Fintype V] [Fintype E]

theorem double_degree (G : Graph V E) (reg : ∀ x, G.deg x = d) :
    ∀ z, (doubleHost G).deg z ≤ d+1 := by
  have full : (univ : Finset (DoubleEdge V E)) = layers univ univ := by
    ext e
    rcases e with ⟨e,i⟩ | x <;> simp [layers]
  rintro ⟨x,i⟩
  rw [Graph.deg,full,deg_layers,← Graph.deg,reg]
  simp

theorem double_extra [DecidableEq E] (G : Graph V E) :
    ∀ z, ((doubleHost G).star (univ \ layers univ ∅) z).card ≤ 1 := by
  have eq : (univ : Finset (DoubleEdge V E)) \ layers univ ∅ = layers ∅ univ := by
    ext e
    rcases e with ⟨e,i⟩ | x <;> simp [layers]
  rintro ⟨x,i⟩
  rw [eq,deg_layers]
  simp [Graph.star]

end
end MultiTotal.Stage
