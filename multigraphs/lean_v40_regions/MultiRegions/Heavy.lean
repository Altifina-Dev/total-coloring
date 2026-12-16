import MultiRegions.High

/-! Each reserve name counted by the assigned group test at a
live vertex survives in the expanded star. The other end lies in
the original core represented by that group. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical Division Walk
open scoped Classical
noncomputable section

private theorem named_mass {V E F : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : Graph V E) (R : Finset E) (x : V) (S : Finset V) (D : Finset F)
    {k : ℝ} (pos : 0 < k) (f : ↥D → E) (inj : Function.Injective f)
    (toS : ∀ a, f a ∈ R ∧
      ((G.a (f a) = x ∧ G.b (f a) ∈ S) ∨ (G.b (f a) = x ∧ G.a (f a) ∈ S))) :
    (D.card:ℝ)/k ≤ ∑ y ∈ S, actual G R k x y := by
  rw [actual_to]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) pos.le
  rw [← card_attach]
  refine card_le_card_of_injOn f ?_ inj.injOn
  intro a _
  obtain ⟨mem,hit⟩ := toS a
  rcases hit with ⟨eq,h⟩ | ⟨eq,h⟩
  · exact mem_filter.mpr ⟨G.mem_star.mpr ⟨mem,.inl eq⟩,by simp [eq,h]⟩
  · have ne : G.a (f a) ≠ x := fun e => G.ne _ (e.trans eq.symm)
    exact mem_filter.mpr ⟨G.mem_star.mpr ⟨mem,.inr eq⟩,by simp [ne,h]⟩

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z γ L : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}

local notation "T" => vertices C G N d

theorem in_core (B : Packing C G μ d θ) (i : J) (y : ↥T)
    (iy : B.ix (B.project y.val) = some i) : y ∈ cores C G N d (.inl i) := by
  obtain ⟨t,_,e⟩ := mem_map.mp ((B.mem_block i _).mpr iy)
  obtain ⟨v,hv,eq,_⟩ := (B.rep_iff i t y.val).mp e.symm
  rw [cores,Physical.union_eq]
  exact mem_map.mpr ⟨v,hv,Subtype.ext eq.symm⟩

variable [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

local notation "M" => expanded C G Q
local notation "R₀" => reserved C G Q O
local notation "H" => Support.graph (C.support G Q reg) B
local notation "S" => live C G N d

variable [DecidableEq E]

include pads in
set_option maxHeartbeats 1800000 in
theorem group_mass (O : Finset ↥(G.activePad P C.K C.opp Q)) (kp : 0 < (k:ℝ))
    (x : ↥T) (hx : x ∈ S) (i : J) :
    (R.plan.count O (.group (B.project x.val) i):ℝ)/k ≤
      ∑ y ∈ cores C G N d (.inl i), actual M (reserved C G Q O) k x y := by
  let D := O.filter (cellMatch H R.plan.X R.plan.W R.plan.cell R.plan.side R.plan.realEdge
    (.group (B.project x.val) i))
  have edge (e : ↥D) :
      ((H).a e.val = B.project x.val ∧ B.ix ((H).b e.val) = some i) ∨
      ((H).b e.val = B.project x.val ∧ B.ix ((H).a e.val) = some i) := by
    rcases (mem_filter.mp e.property).2.2 with ⟨a,_,_,w,b⟩ | ⟨a,_,_,w,b⟩
    · exact .inl ⟨a,(other_cell R _ w).symm.trans b⟩
    · exact .inr ⟨a,(other_cell R _ w).symm.trans b⟩
  have off := ((mem_live C G N d x).mp hx).2
  have kept (e : ↥D) : e.val ∈ ground C G Q := by
    refine stays Q pads x hx e.val ?_
    exact (edge e).imp (fun h => B.isolated off _ h.1) (fun h => B.isolated off _ h.1)
  let f (e : ↥D) : Edge (activeGraph C G Q) T E := .inl ⟨e.val,kept e⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    simpa only [f,Sum.inl.injEq,Subtype.mk.injEq] using eq
  refine named_mass M (reserved C G Q O) x (cores C G N d (.inl i)) D kp f inj ?_
  intro e
  refine ⟨(mem_select (E := E) (activeGraph C G Q) T O ⟨e.val,kept e⟩).mpr
    (mem_filter.mp e.property).1,?_⟩
  rcases edge e with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨Subtype.ext (B.isolated off _ a),in_core B i ((M).b (f e)) b⟩
  · exact .inr ⟨Subtype.ext (B.isolated off _ a),in_core B i ((M).a (f e)) b⟩

include pads in
theorem heavy (h : Entry.Reserved R.frame O k N j z)
    (data : Shortcut.Data M R₀ (A C G N d) (Physical.B C G N d) S d γ k L μ)
    (x : ↥T) (hx : x ∈ S) (high : B.project x.val ∈ R.plan.W)
    (i : J) (cell : R.plan.cell (B.project x.val) = some i) :
    7/(40*(μ:ℝ)) ≤ ∑ y ∈ cores C G N d (.inl i),
      Shortcut.reserve (A C G N d) (Physical.B C G N d) (actual M R₀ k) x y := by
  simp only [Shortcut.reserve_live _ _ _ _ data.zones hx]
  have mp := data.mp
  refine le_trans ?_ (group_mass R pads O data.up x hx i)
  rw [div_le_div_iff₀ (by positivity) data.up,mul_comm _ (40*(μ:ℝ))]
  exact h.home i _ (mem_filter.mpr ⟨high,cell⟩)

include pads in
theorem heavy_high (h : Entry.Reserved R.frame O k N j z)
    (data : Shortcut.Data M R₀ (A C G N d) (Physical.B C G N d) S d γ k L μ)
    (x : ↥T) (hx : x ∈ high R) (i : Core C) (cell : home R x = some i) :
    7/(40*(μ:ℝ)) ≤ ∑ y ∈ cores C G N d i,
      Shortcut.reserve (A C G N d) (Physical.B C G N d) (actual M R₀ k) x y := by
  cases i with
  | inl i =>
    exact heavy R pads h data x (mem_filter.mp hx).1 ((mem_high R x).mp hx) i
      ((home_eq R x i).mp cell)
  | inr i =>
    cases eq : R.plan.cell (B.project x.val) <;> simp [home,eq] at cell

end
end MultiTotal.Regions
