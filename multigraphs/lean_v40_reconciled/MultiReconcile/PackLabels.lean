import MultiReconcile.PackNumbers
import MultiReconcile.PackOrdinary
import MultiGrouped.Place

/-! Choose the ordinary packing by next fit and reserve equal numbers of
empty representatives on opposite shores. On a paired core use only
an initial subset on each shore in the reverse deletion algorithm.
The smaller sets meet the existing interface for the stage construction. -/

namespace MultiTotal.Division

private theorem active_counts (μ D l r : ℕ) (b θ : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (bn : 0 ≤ b) (diff : (D:ℝ)*|(l:ℝ)-r| ≤ b) :
    ∃ R S : ℕ, R+r = S+l ∧ (R+S)%2 = (l+r)%2 ∧ 10000*μ ≤ min R S ∧
      0.999 * ((max R S : ℕ):ℝ) ≤ ((min R S : ℕ):ℝ) ∧
      Real.sqrt (2*b) + b/(6*(θ*D)) < ((min R S : ℕ):ℝ) ∧
      ((R+S:ℕ):ℝ) ≤ numberBound μ D b θ ∧ min R S ≤ printedMin μ D l r b θ := by
  obtain ⟨R,S,eq,par,large,ratio,room,size⟩ :=
    bipartite_numbers μ D l r b θ mp dp tp bn diff
  by_cases le : min R S ≤ printedMin μ D l r b θ
  · exact ⟨R,S,eq,par,large,ratio,room,size,le⟩
  obtain ⟨U,W,eq',par',large',ratio',room',_,_,low⟩ :=
    printed_numbers μ D l r b θ mp dp tp bn diff
  exact ⟨U,W,eq',par',large',ratio',room',(Nat.cast_le.mpr
    (show U+W ≤ R+S by omega)).trans size,low.le⟩

end MultiTotal.Division

namespace MultiTotal.Graph

open Finset TotalColoring.Host Division
open scoped Classical
noncomputable section

private theorem inside_of_ends {V E : Type} [Fintype E] {G : Graph V E} {e : E}
    {Y : Finset V} (ha : G.a e ∈ Y) (hb : G.b e ∈ Y) : e ∈ G.inside Y :=
  mem_filter.mpr ⟨mem_univ _,ha,hb⟩

variable {V E I J : Type} [DecidableEq V] (G : Graph V E) {μ d : ℕ} {θ : ℝ}

private theorem choose_paired (A : Finset E) (L R : Finset V)
    (mp : 1 ≤ μ) (dp : 0 < d) (tp : 0 < θ) (dis : Disjoint L R)
    (wt : ∀ x ∈ L ∪ R, ((G.star A x).card:ℝ) ≤ 2*(θ*d)) (ne : R.Nonempty)
    (diff : (d:ℝ)*|(L.card:ℝ)-R.card| ≤ ∑ x ∈ L ∪ R, ((G.star A x).card:ℝ)) :
    ∃ B : G.Labels A L R μ d θ, 0 < B.r ∧ min B.l B.r ≤
      printedMin μ d L.card R.card (∑ x ∈ L ∪ R, ((G.star A x).card:ℝ)) θ := by
  let b := ∑ x ∈ L ∪ R, ((G.star A x).card:ℝ)
  have bn : 0 ≤ b := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have up : 0 < θ*(d:ℝ) := by positivity
  have shore (S : Finset V) (sub : S ⊆ L ∪ R) {t : ℕ}
      (room : Real.sqrt (2*b) + b/(6*(θ*d)) < (t:ℝ)) :=
    G.pack_names S A bn up (fun x hx => wt x (sub hx))
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _) room
  obtain ⟨l,r,eq,par,large,ratio,room,size,small⟩ :=
    active_counts μ d L.card R.card b θ mp dp tp bn diff
  obtain ⟨a,pa,la⟩ := shore L subset_union_left (room.trans_le (Nat.cast_le.mpr (min_le_left l r)))
  obtain ⟨c,pc,lc⟩ := shore R subset_union_right (room.trans_le (Nat.cast_le.mpr (min_le_right l r)))
  let f : V → Fin l ⊕ Fin r := fun x => if x ∈ L then .inl (a x) else .inr (c x)
  have left (x : V) (hx : x ∈ L) : f x = .inl (a x) := by simp [f,hx]
  have right (x : V) (hx : x ∈ R) : f x = .inr (c x) := by
    have out : x ∉ L := fun xl => disjoint_left.mp dis xl hx
    simp [f,out]
  have rp : 0 < r := by omega
  refine ⟨⟨l,r,f,fun x hx => ⟨_,left x hx⟩,fun x hx => ⟨_,right x hx⟩,?_,?_,
    by rwa [card_union_of_disjoint dis],large.trans (min_le_left _ _),
    fun _ => ⟨large.trans (min_le_right _ _),ratio,eq⟩,size,fun h => (ne.ne_empty h).elim⟩,rp,small⟩
  · intro e he ha hb
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · rw [left _ ha,left _ hb]
      exact fun h => pa e he ha hb (Sum.inl.inj h)
    · simp [left _ ha,right _ hb]
    · simp [right _ ha,left _ hb]
    · rw [right _ ha,right _ hb]
      exact fun h => pc e he ha hb (Sum.inr.inj h)
  · intro i
    rw [mul_assoc]
    cases i with
    | inl t =>
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)) (la t)
      intro x hx
      obtain ⟨inS,eqf⟩ := mem_filter.mp hx
      rcases mem_union.mp inS with xl | xr
      · rw [left _ xl] at eqf
        exact mem_filter.mpr ⟨xl,Sum.inl.inj eqf⟩
      · rw [right _ xr] at eqf
        contradiction
    | inr t =>
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)) (lc t)
      intro x hx
      obtain ⟨inS,eqf⟩ := mem_filter.mp hx
      rcases mem_union.mp inS with xl | xr
      · rw [left _ xl] at eqf
        contradiction
      · rw [right _ xr] at eqf
        exact mem_filter.mpr ⟨xr,Sum.inr.inj eqf⟩

variable [Fintype E] {P : Parts I V} {C : Grouping P J}
local notation "cost" => (fun x => ((Finset.card (G.star (G.keptEdges P) x)):ℝ))

def PrintedChoice (i : J) (B : G.Labels (G.keptEdges P) (C.L i) (C.R i) μ d θ) : Prop :=
  (P.opposite (C.head i) = C.head i →
    (∃ f : V → Fin B.l, (∀ x, B.f x = .inl (f x)) ∧ OrdinaryTrace (C.L i) cost μ (θ*d) f) ∧
    (B.l:ℝ) ≤ 10000*μ + 2 + Grouping.weight (P := P) G (C.body i)/(6*(θ*d))) ∧
  (P.opposite (C.head i) ≠ C.head i → 0 < B.r ∧ min B.l B.r ≤
    printedMin μ d (C.L i).card (C.R i).card (Grouping.weight (P := P) G (C.body i)) θ)

theorem Grouping.packing_printed (C : Grouping P J)
    (mp : 1 ≤ μ) (dp : 0 < d) (tp : 0 < θ) (reg : ∀ x, G.deg x = d)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (ne : ∀ i, (P.part (P.opposite (C.head i))).Nonempty) :
    ∃ B : Packing C G μ d θ, ∀ i, PrintedChoice G (C := C) i (B.label i) := by
  have make (i : J) :
      ∃ B : G.Labels (G.keptEdges P) (C.L i) (C.R i) μ d θ, PrintedChoice G (C := C) i B := by
    have wt (x : V) (hx : x ∈ C.L i ∪ C.R i) : cost x ≤ 2*(θ*d) := by
      obtain ⟨j,hj,hx'⟩ := C.index (j := i) hx
      exact cap j hj x hx'
    by_cases fixed : P.opposite (C.head i) = C.head i
    · have emp : C.R i = ∅ := by simp [Grouping.R,fixed]
      have body : C.L i ∪ C.R i = C.L i := by rw [emp,union_empty]
      obtain ⟨l,f,trace,load,par,big,bound,size⟩ := ordinary_printed (C.L i) cost μ d θ mp dp tp
        (fun x hx => ⟨Nat.cast_nonneg _,wt x (mem_union_left _ hx)⟩)
      refine ⟨⟨l,0,fun x => .inl (f x),fun x _ => ⟨_,rfl⟩,?_,?_,?_,?_,big,
        fun h => (h rfl).elim,?_,fun _ => rfl⟩,fun _ => ⟨⟨f,fun _ => rfl,trace⟩,?_⟩,
          fun h => (h fixed).elim⟩
      · simp [emp]
      · intro e he ha hb
        rw [body] at ha hb
        exfalso
        apply (mem_filter.mp he).2 (C.head i)
        rw [G.retained_ordinary _ _ fixed]
        exact inside_of_ends ha hb
      · rw [body]
        rintro (t|t)
        · simpa only [Sum.inl.injEq] using load t
        · exact Fin.elim0 t
      · rwa [body,add_zero]
      · rw [body]
        exact size
      · change (l:ℝ) ≤ 10000*μ + 2 + Grouping.weight (P := P) G (C.body i)/(6*(θ*d))
        rw [Grouping.body,body]
        exact bound
    have hr : (C.R i).Nonempty := by simpa only [Grouping.R,ite_eq_right fixed] using ne i
    obtain ⟨B,h⟩ := G.choose_paired _ _ _ mp dp tp (C.disjoint i) wt hr (C.diff G reg i hr)
    exact ⟨B,fun h => (fixed h).elim,fun _ => h⟩
  choose B h using make
  exact ⟨⟨B⟩,h⟩

end
end MultiTotal.Graph
