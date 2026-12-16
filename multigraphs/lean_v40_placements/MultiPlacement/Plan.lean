import MultiSide.Plan
import MultiReplacement.Choose

/-! Local plans retain the representatives of both sides through
assembly and coloring. Each local model uses p as its auxiliary
cut parameter. The host exposure bounds are in Replacement.Before. -/

namespace MultiTotal.Placement

open Finset Attach MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {p : ℕ} {θ b : ℝ}

def LocalPlan (G : Graph V E) (S U W : Finset V) (paired : Prop) (s : ℤ)
    (p : ℕ) (θ b : ℝ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (f : V → C) (F : Type) (_ : Fintype F) (H : Graph C F),
    let w := sumAt G S f
    2 ≤ Fintype.card C ∧
    (∀ e, G.a e ∈ S → G.b e ∈ S → f (G.a e) ≠ f (G.b e)) ∧
    Model H p p w θ ∧ (¬paired → (Fintype.card C:ℝ) ≤ b) ∧
    (paired → ∃ A B z, Side.Paired H p p w θ s A B z ∧
      (∀ x ∈ S, (f x ∈ A ↔ x ∈ U) ∧ (f x ∈ B ↔ x ∈ W)) ∧
      (A.card:ℝ) ≤ b ∧ (B.card:ℝ) ≤ b)

section Local

variable (G : Graph V E) {S U W : Finset V} {s : ℤ}

local notation "b₀" => incidences G univ S
local notation "aCount" => incidences G univ U
local notation "bCount" => incidences G univ W

theorem ordinary_plan (empty : G.inside S = ∅) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count (b₀) p 0 ≤ p)
    (cap : ∀ v ∈ S, (G.deg v:ℝ) ≤ p/200)
    (bound : (count (b₀) p 0:ℝ) + 1 ≤ b) :
    LocalPlan G S U W False s p θ b := by
  obtain ⟨C,fin,f,F,inst,H,_,_,_,many,sep,model,card,_⟩ :=
    Replacement.ordinary_data G empty even pos tiny size cap
  refine ⟨C,fin,f,F,inst,H,many,sep,model,fun _ => ?_,fun bad => bad.elim⟩
  rw [card,Nat.cast_add,Nat.cast_one]
  exact bound

theorem paired_plan (apart : Disjoint U W) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count ((aCount)+(bCount)) p s.natAbs ≤ p)
    (cap : ∀ v ∈ U ∪ W, (G.deg v:ℝ) ≤ p/200)
    (signed : 100 * |signedLate p (aCount) (bCount) s| ≤ p)
    (bound : (count ((aCount)+(bCount)) p s.natAbs:ℝ) + 1 ≤ b) :
    LocalPlan G (U ∪ W) U W True s p θ b := by
  obtain ⟨C,fin,f,F,inst,H,A,B,z,many,sep,data,agree,left,right⟩ :=
    Replacement.paired_data G apart even pos tiny size cap signed
  refine ⟨C,fin,f,F,inst,H,many,sep,data.model,fun no => (no trivial).elim,
    fun _ => ⟨A,B,z,data,agree,?_,?_⟩⟩
  · exact (Nat.cast_le.mpr left).trans ((le_add_of_nonneg_right zero_le_one).trans bound)
  · exact (Nat.cast_le.mpr right).trans ((le_add_of_nonneg_right zero_le_one).trans bound)

end Local

structure Placed (G : Graph V E) (S U W : I → Finset V) (paired : I → Prop)
    (s : I → ℤ) (p : ℕ) (θ b : ℝ) {C F : I → Type}
    [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]
    (loc : V → Option (Σ i, C i)) (H : ∀ i, Graph (C i) (F i)) : Prop where
  parts : ∀ i, part loc i = S i
  stays : Attach.stays loc = Odd.untouched S
  many : ∀ i, 2 ≤ Fintype.card (C i)
  model : ∀ i, Model (H i) p p (load G loc i) θ
  plain : ∀ i, ¬paired i → (Fintype.card (C i):ℝ) ≤ b
  both : ∀ i, paired i → ∃ A B z,
    Side.Paired (H i) p p (load G loc i) θ (s i) A B z ∧
    (∀ x, target loc x ∈ A.map (node V C i) ↔ x ∈ U i) ∧
    (∀ x, target loc x ∈ B.map (node V C i) ↔ x ∈ W i) ∧
    (A.card:ℝ) ≤ b ∧ (B.card:ℝ) ≤ b

variable [Fintype I]

def Colored (G : Graph V E) (S U W : I → Finset V) (paired : I → Prop)
    (s : I → ℤ) (p : ℕ) (θ b : ℝ) : Prop :=
  ∃ (C F : I → Type) (_ : ∀ i, Fintype (C i)) (_ : ∀ i, Fintype (F i))
    (loc : V → Option (Σ i, C i)) (sep : Separate G loc) (H : ∀ i, Graph (C i) (F i)),
    Placed G S U W paired s p θ b loc H ∧ Nonempty ((assemble G loc sep H).Painting (Fin p))

variable [DecidableEq V] [DecidableEq E] {G : Graph V E} {Z : Finset V} {R : Finset E}
    {S U W : I → Finset V} {paired : I → Prop} {s : I → ℤ}
    {d μ k n : ℕ} {g θ₁ γ : ℝ}

theorem color (before : Replacement.Before G Z R S p d μ k n g θ θ₁ γ)
    (parts : ∀ i, paired i → S i = U i ∪ W i)
    (plans : ∀ i, LocalPlan G (S i) (U i) (W i) (paired i) (s i) p θ b) :
    Colored G S U W paired s p θ b := by
  unfold LocalPlan at plans
  choose C fin f F inst H ok using plans
  let : ∀ i, Fintype (C i) := fin
  let : ∀ i, Fintype (F i) := inst
  let loc := route S f before.apart
  obtain ⟨sep,c,proper,_⟩ := before.route_color f H (fun i => (ok i).1)
    (fun i => (ok i).2.1) (fun i => (ok i).2.2.1)
  let M : (assemble G loc sep H).Painting (Fin p) :=
    ⟨c,fun {x _ _} a b => proper x ((assemble G loc sep H).mem_star.mpr ⟨mem_univ _,a⟩)
      ((assemble G loc sep H).mem_star.mpr ⟨mem_univ _,b⟩)⟩
  have weight (i) : load G loc i = sumAt G (S i) (f i) :=
    funext (route_load G S f before.apart i)
  refine ⟨C,F,fin,inst,loc,sep,H,⟨route_part S f before.apart,route_stays S f before.apart,
    fun i => (ok i).1,?_,fun i => (ok i).2.2.2.1,?_⟩,⟨M⟩⟩
  · intro i
    rw [weight]
    exact (ok i).2.2.1
  · intro i pair
    obtain ⟨A,B,z,h,agree,left,right⟩ := (ok i).2.2.2.2 pair
    refine ⟨A,B,z,by rw [weight]; exact h,?_,?_,left,right⟩
    · exact Side.route_image f before.apart i A _ (by rw [parts i pair]; exact subset_union_left)
        (fun x hx => (agree x hx).1)
    · exact Side.route_image f before.apart i B _ (by rw [parts i pair]; exact subset_union_right)
        (fun x hx => (agree x hx).2)

end
end MultiTotal.Placement
