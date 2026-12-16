import MultiIteration.Setting
import MultiSwitch.Begin
import MultiCopies.Track
import MultiTransition.FullStock

/-! Start the iteration with a single copy of the doubled graph.
All old names are issued. The new names are available for later
exchanges and do not yet contribute to a degree or a signed count. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers Transition
open scoped Classical

variable {V E F I : Type}

private theorem unit_stock (L Z : I → Finset V) {R : Graph (Unit × V) F} {O S : Finset F}
    (h : Switch.Stock R O S (fun i => (L i).map (put ())) (fun i => (Z i).map (put ()))) :
    Switch.Stock R O S (fun ki : Unit × I => (L ki.2).map (put ki.1))
      (fun ki => (Z ki.2).map (put ki.1)) := by
  refine ⟨h.dis,h.unique,fun x y => ?_⟩
  rw [h.all]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨((),i),hi⟩
  · rintro ⟨⟨⟨⟩,i⟩,hi⟩
    exact ⟨i,hi⟩

private theorem unit_past [Fintype E] [DecidableEq E] [DecidableEq F] (G : Graph V E)
    (R : Graph (Unit × V) F) (D : Finset E) (d : ℕ)
    (past : ∀ x, (G.star (univ \ D) x).card ≤ 1) :
    ∀ x, (((graph G R).star (copies Unit F univ \ copies Unit F D) x).card:ℝ) ≤
      earlierCost d 0 := by
  have eq : copies Unit F univ \ copies Unit F D = copies Unit F (univ \ D) := by
    ext e
    rcases e with ⟨k,e⟩ | f <;> simp
  rintro ⟨k,x⟩
  rw [eq,star_copies,card_map]
  simp only [earlierCost,Nat.cast_zero,zero_mul,add_zero]
  exact_mod_cast past x

variable {J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A : Finset E}
    {N j g a l : ℕ} {b η θ z : ℝ} {V₀ E₀ : Type} {G₀ : Graph V₀ E₀}
    [Fintype V₀] [Fintype E₀] [DecidableRel G₀.underlying.Adj]
    {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
    {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}

set_option maxHeartbeats 900000 in
theorem start (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (ok : T.Legal A)
    (tr : T.Track A g j (2*b/3) (5/((T.D-1:ℕ):ℝ)+(T.D:ℝ)^(-(1:ℝ)/8)/z))
    (up : g ≤ T.D) (even : Even g) (low : 10*z*T.D ≤ (g:ℝ))
    (past : ∀ x, (G.star (univ \ T.A) x).card ≤ 1)
    (ends : ∀ x y, Switch.pair L Z x y → x ∈ T.pad ∧ y ∈ T.pad ∧ T.tag x = T.tag y)
    (mult : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y).card ≤ T.μ) :
    ∃ idx : V → Option (Fin p),
      let M := Switch.initial G univ L Z h.shore.sep
      let T' := Switch.slotFrame T (Graph.simpleNames M) idx
      let L' := fun ki : Unit × I => (L ki.2).map (put ki.1)
      let Z' := fun ki : Unit × I => (Z ki.2).map (put ki.1)
      Setting T' Y Z₀ L' Z' (fun ki => w ki.2) (repeatTests Unit H) j a l b η θ z ∧
        Working T' L' Z' (copies Unit (↥M.edgeSet) A) (copies Unit (↥M.edgeSet) univ)
          (vertical E univ) g 0 j l N b η z := by
  let M := Switch.initial G univ L Z h.shore.sep
  let R := Graph.simpleNames M
  obtain ⟨stock,cap,idx,lay,legal⟩ := Switch.begin_slots T h.lay h.s.mp ok L Z h.shore.sep ends mult
  have nn : 0 ≤ 5/((T.D-1:ℕ):ℝ)+(T.D:ℝ)^(-(1:ℝ)/8)/z := by
    have := h.s.zp
    positivity
  have copy := frame_track T R (fun _ => True) (artLab idx) univ nn tr
  have fees := first_fees copy h.sc.limits.start (2^l) (drift T.μ N η (20*z))
  refine ⟨idx,h.copy R (fun _ => True) (artLab idx) univ lay,unit_stock L Z stock,?_,
    begin_full Unit E (↥M.edgeSet),legal,?_,unit_past G R T.A T.D past,fees,even,?_,low⟩
  · rintro (⟨k,e⟩ | f) he
    · exact (inl_mem_copies _ _ k e).mpr (mem_univ _)
    · exact (inr_notMem_copies Unit A f he).elim
  · rintro ⟨k,x⟩ hx ⟨u,y⟩ hy
    exact cap (k,x) (mem_union_left _ ((plan_X P R (fun _ => True) (artLab idx) k x).mp hx))
      (u,y) (mem_union_left _ ((plan_X P R (fun _ => True) (artLab idx) u y).mp hy))
  · rw [mul_zero,zero_add]
    exact up

end MultiTotal.Iteration
