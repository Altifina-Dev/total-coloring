import MultiSurvive.Shore
import MultiMain.FirstProperty

/-!
Count the original incidences from an exterior vertex on the padded
host. A paired core may cost twelve units of class error. The initial
degree estimate costs four more. Neither estimate uses the parameter
controlling subsequent changes to the reserve.
-/

namespace MultiTotal.Stage

open Finset Graph Factor PadClasses Protect TotalColoring.Host TotalColoring.Reserve
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I] {G : Graph V E}
    {d j : ℕ} {θ₁ γ : ℝ}

theorem core_initial [DecidableEq E] {R : Finset E} {C : PadClasses G I}
    {lab : V → E → Label (θ₁ * γ)} {x : V} {i : I}
    (ref : C.Refines (θ₁ * γ) d lab)
    (cl : ∀ x q, |(classCount G lab R x q : ℝ) - share j * classCount G lab univ x q| ≤ 6)
    (tot : share j * d - 4 ≤ ((G.star R x).card : ℝ))
    (hx : C.exterior x) (hi : C.small i) (eq : γ = 4*share j) (ts : θ₁ ≤ 1)
    (few : ((C.core x i).card : ℝ) ≤ (1-θ₁/2)*d) :
    θ₁*γ*d/8 - 16 ≤ ((G.star R x \ C.core x i).card : ℝ) := by
  have within : G.star R x ∩ C.core x i = R ∩ C.core x i := by
    ext e
    rw [mem_inter,mem_inter,G.mem_star]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(C.mem_core.mp h.2).elim
      (fun he => (C.mem_shore.mp he).1) (fun he => (C.mem_shore.mp he).1)⟩,h.2⟩⟩
  have sum := congrArg (Nat.cast : ℕ → ℝ)
    (card_sdiff_add_card_inter (G.star R x) (C.core x i))
  rw [within,Nat.cast_add] at sum
  have upper := core_upper ref cl hx hi eq ts few
  rw [eq]
  linarith only [tot,sum,upper]

variable [Fintype V] {P : Parts I V} {N k : ℕ} {Q : G.PadGraphs P N d}
    {small : I → Prop} {x : V} {i : I}

theorem shore_original (G : Graph V E) (P : Parts I V) (Q : G.PadGraphs P N d)
    (small : I → Prop) (hx : P.exterior x) (i : I) :
    (((G.hostClasses P Q small).shore (.inl x) i).card : ℝ) = G.edgeTo (P.part i) x := by
  rw [G.edgeTo_star,Nat.cast_inj]
  symm
  let L := (G.star univ x).filter (fun e => G.other x e ∈ P.part i)
  have keep (e : E) (he : e ∈ L) : e ∈ G.keptEdges P := by
    have mem := (mem_filter.mp he).1
    rw [← G.kept_exterior P hx] at mem
    exact (G.mem_star.mp mem).1
  refine card_bij (fun e he => .inl (.inl (⟨e,keep e he⟩ : G.keptEdges P))) ?_ ?_ ?_
  · intro e he
    rw [G.hostShore_mem]
    obtain ⟨h,p⟩ := mem_filter.mp he
    exact ⟨(G.mem_star.mp h).2,p⟩
  · intro e _ f _ eq
    exact congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
  · intro e he
    obtain ⟨f,rfl⟩ := G.hostShore_orig P Q small he
    obtain ⟨inc,mem⟩ := (G.hostShore_mem P Q small x i f).mp he
    exact ⟨f.val,mem_filter.mpr ⟨G.mem_star.mpr ⟨mem_univ _,inc⟩,mem⟩,rfl⟩

variable {lab : G.PadVertex P N d → (G.padHost P Q).EdgeType → Label (θ₁ * γ)}
    {R R' : Finset (G.padHost P Q).EdgeType} {F : Finset E} {z : ℝ}
    (ref : (G.hostClasses P Q small).Refines (θ₁ * γ) d lab)
    (cl : ∀ x q, |(classCount (G.padHost P Q) lab R x q : ℝ) -
      share j * classCount (G.padHost P Q) lab univ x q| ≤ 6)

include ref cl

set_option maxHeartbeats 850000 in
theorem shore_initial (hx : P.exterior x) (hi : small i) (tp : 0 ≤ θ₁) (gs : γ ≤ 1)
    (many : θ₁*d/4 ≤ G.edgeTo (P.part i) x) :
    |((R ∩ (G.hostClasses P Q small).shore (.inl x) i).card : ℝ) -
      share j * G.edgeTo (P.part i) x| ≤ 6 := by
  rw [← shore_original G P Q small hx i] at many ⊢
  exact shore_large (G := G.padHost P Q) (C := G.hostClasses P Q small) (R := R)
    (θ₁ := θ₁) (γ := γ) (lab := lab) (j := j) (d := d) (x := .inl x) (i := i)
    ref cl ⟨x,rfl,hx⟩ hi tp gs many

set_option maxHeartbeats 850000 in
theorem outside_initial (first : FirstProperty G P Q F R R' j k z)
    (hx : P.exterior x) (hi : small i) (eq : γ = 4*share j) (ts : θ₁ ≤ 1)
    (few : G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ₁/2)*d) :
    θ₁*γ*d/8 - 16 ≤
      (((G.padHost P Q).star R (.inl x) \ (G.hostClasses P Q small).core (.inl x) i).card : ℝ) := by
  have total : k ≤ ((G.padHost P Q).star R (.inl x)).card + 1 := by
    rcases first.initial (.inl x) with h | h <;> omega
  have tot : (k : ℝ) ≤ ((G.padHost P Q).star R (.inl x)).card + 1 := by exact_mod_cast total
  rw [← G.hostCore_count P Q small hx i] at few
  exact core_initial (G := G.padHost P Q) (C := G.hostClasses P Q small) (R := R)
    (θ₁ := θ₁) (γ := γ) (lab := lab) (j := j) (d := d) (x := .inl x) (i := i)
    ref cl (by linarith only [first.low,tot]) ⟨x,rfl,hx⟩ hi eq ts few

end MultiTotal.Stage
