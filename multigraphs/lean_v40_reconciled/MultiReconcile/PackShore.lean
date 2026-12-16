import MultiReconcile.PackLabels
import MultiGrouped.Block

/-! The full representative sets of the auxiliary graph. Their old
points retain all original names. Each new pair uses one common index. -/

namespace MultiTotal.Graph.Packing

open Finset TotalColoring.Host Division
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype E] {G : Graph V E} {P : Parts I V} [DecidableEq V]
    {C : Grouping P J} {μ d : ℕ} {θ : ℝ} (B : Packing C G μ d θ)

def extra (i : J) : ℕ :=
  if P.opposite (C.head i) = C.head i then 0 else
    printedMin μ d (C.L i).card (C.R i).card (Grouping.weight (P := P) G (C.body i)) θ -
      min (B.label i).l (B.label i).r

abbrev NewKeys := Σ i, Fin (B.extra i)

def place (i : J) (w : Bool) : Fin (B.extra i) ↪ B.NewKeys × Bool where
  toFun k := (⟨i,k⟩,w)
  inj' _ _ h := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2

def emptyShore (i : J) (w : Bool) := univ.map (B.place i w)

def fullShore (U : Type) (i : J) (w : Bool) :=
  (B.shore U i w).disjSum (B.emptyShore i w)

@[simp] theorem empty_mem (i : J) (w : Bool) (k : B.NewKeys) (s : Bool) :
    (k,s) ∈ B.emptyShore i w ↔ k.fst = i ∧ s = w := by
  constructor
  · intro h
    obtain ⟨_,_,eq⟩ := mem_map.mp h
    exact ⟨(congrArg Sigma.fst (congrArg Prod.fst eq)).symm,(congrArg Prod.snd eq).symm⟩
  · rcases k with ⟨j,t⟩
    rintro ⟨rfl,rfl⟩
    exact mem_map.mpr ⟨t,mem_univ _,rfl⟩

theorem full_card (U : Type) (i : J) (w : Bool) :
    (B.fullShore U i w).card = (if w then (B.label i).l else (B.label i).r) + B.extra i := by
  rw [fullShore,card_disjSum,B.card_shore,emptyShore,card_map,card_univ,Fintype.card_fin]

variable (U : Type) (i : J)
local notation "l₀" => Finset.card (B.fullShore U i true)
local notation "r₀" => Finset.card (B.fullShore U i false)
local notation "b₀" => Grouping.weight (P := P) G (C.body i)

def PrintedSizes : Prop :=
  (l₀ + r₀)%2 = (C.body i).card%2 ∧
  ((l₀+r₀:ℕ):ℝ) ≤ numberLimit μ d b₀ θ ∧
  ((max l₀ r₀:ℕ):ℝ) ≤ numberBound μ d b₀ θ ∧
  (P.opposite (C.head i) = C.head i →
    r₀ = 0 ∧ 10000*μ ≤ l₀ ∧ (l₀:ℝ) ≤ 10000*μ + 2 + b₀/(6*(θ*d))) ∧
  (P.opposite (C.head i) ≠ C.head i →
    l₀ + (C.R i).card = r₀ + (C.L i).card ∧
    min l₀ r₀ = printedMin μ d (C.L i).card (C.R i).card b₀ θ ∧
    10000*μ ≤ min l₀ r₀ ∧ 0.999 * ((max l₀ r₀:ℕ):ℝ) ≤ ((min l₀ r₀:ℕ):ℝ))

theorem printed_sizes (mp : 1 ≤ μ) (dp : 0 < d) (tp : 0 < θ) (reg : ∀ x, G.deg x = d)
    (ne : (P.part (P.opposite (C.head i))).Nonempty)
    (h : PrintedChoice G (C := C) i (B.label i)) : B.PrintedSizes U i := by
  have bn : 0 ≤ b₀ := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have parity : (l₀ + r₀)%2 = (C.body i).card%2 := by
    have old : ((B.label i).l + (B.label i).r)%2 = (C.body i).card%2 := (B.label i).parity
    simp only [B.full_card,ite_true,Bool.false_eq_true,ite_false]
    omega
  refine ⟨parity,?_⟩
  by_cases fixed : P.opposite (C.head i) = C.head i
  · have emp : C.R i = ∅ := by simp [Grouping.R,fixed]
    have right := (B.label i).ordinary emp
    have size : (((B.label i).l:ℕ):ℝ) ≤ numberBound μ d b₀ θ := by
      have old := (B.label i).size
      rw [right,add_zero] at old
      exact old
    have l : l₀ = (B.label i).l := by simp [B.full_card,extra,fixed]
    have r : r₀ = 0 := by simp [B.full_card,extra,fixed,right]
    rw [l,r,add_zero,max_eq_left (Nat.zero_le _)]
    exact ⟨size.trans (numberBound_le μ d _ θ tp bn),size,
      fun _ => ⟨rfl,(B.label i).large,(h.1 fixed).2⟩,fun e => (e fixed).elim⟩
  have hr : (C.R i).Nonempty := by simpa only [Grouping.R,ite_eq_right fixed] using ne
  obtain ⟨rp,low⟩ := h.2 fixed
  have offset := ((B.label i).paired rp.ne').2.2
  obtain ⟨l,r,eq,_,big,ratio,_,size,cap,k⟩ :=
    printed_numbers μ d (C.L i).card (C.R i).card b₀ θ mp dp tp bn (C.diff G reg i hr)
  have both : l₀ = l ∧ r₀ = r := by
    simp only [B.full_card,extra,ite_eq_right fixed,ite_true,Bool.false_eq_true,ite_false]
    omega
  rw [both.1,both.2]
  exact ⟨cap,size,fun e => (fixed e).elim,fun _ => ⟨eq,k,big,ratio⟩⟩

theorem full_global (h : B.PrintedSizes U i) (mp : 1 ≤ μ) (dp : 0 < d)
    (tp : 0 < θ) (tl : θ ≤ 1) {η : ℝ} (ep : 0 < η) (el : η ≤ 1)
    (tiny : θ ≤ 1/2 ∨ η ≤ 1/4) (cap : b₀ ≤ 2*η*d^2) (large : 4 ≤ Real.sqrt η*d) :
    ((l₀+r₀:ℕ):ℝ) ≤ 10^5*(μ:ℝ)*Real.sqrt η/θ*d :=
  h.2.1.trans (numberLimit_le μ d b₀ θ η mp dp tp tl ep el tiny cap large)

theorem full_typed (h : B.PrintedSizes U i) (mp : 1 ≤ μ) (dp : 0 < d)
    (tp : 0 < θ) (tl : θ ≤ 1/4) {N : ℕ} {a : ℝ} (ap : 0 < a) (al : a ≤ 1)
    (cap : b₀ ≤ 2*((N:ℝ)+2)*a*d^2) (large : 1 ≤ Real.sqrt a*d) :
    ((l₀+r₀:ℕ):ℝ) ≤ 10^5*(μ:ℝ)*(N+2)*Real.sqrt a/θ*d :=
  h.2.1.trans (printed_type μ d N b₀ θ a mp dp tp tl ap al cap large)

end
end MultiTotal.Graph.Packing
