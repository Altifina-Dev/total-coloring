import MultiSide.Local
import MultiAttach.Choose

/-! Choose the local models together with their two sides. The
attachment preserves the inverse images of the representatives. -/

namespace MultiTotal.Side

open Finset Attach
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {p : ℕ} {θ b : ℝ} {S U W : I → Finset V} {s : I → ℤ} {paired : I → Prop}

def LocalPlan (G : Graph V E) (S U W : Finset V) (paired : Prop) (s : ℤ)
    (p : ℕ) (θ b : ℝ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (f : V → C) (F : Type) (_ : Fintype F) (H : Graph C F),
    let w := sumAt G S f
    let cut := (G.boundary S).card
    (∀ e, G.a e ∈ S → G.b e ∈ S → f (G.a e) ≠ f (G.b e)) ∧
    Model H p cut w θ ∧ (¬paired → (Fintype.card C:ℝ) ≤ b) ∧
    (paired → ∃ A B z, Paired H p cut w θ s A B z ∧
      (∀ x ∈ S, (f x ∈ A ↔ x ∈ U) ∧ (f x ∈ B ↔ x ∈ W)) ∧
      (A.card:ℝ) ≤ b ∧ (B.card:ℝ) ≤ b)

structure Placement (G : Graph V E) (S U W : I → Finset V) (paired : I → Prop)
    (s : I → ℤ) (p : ℕ) (θ b : ℝ) {C F : I → Type}
    [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]
    (loc : V → Option (Σ i, C i)) (H : ∀ i, Graph (C i) (F i)) : Prop where
  parts : ∀ i, part loc i = S i
  stays : Attach.stays loc = Odd.untouched S
  model : ∀ i, Model (H i) p (G.boundary (S i)).card (load G loc i) θ
  plain : ∀ i, ¬paired i → (Fintype.card (C i):ℝ) ≤ b
  both : ∀ i, paired i → ∃ A B z,
    Paired (H i) p (G.boundary (S i)).card (load G loc i) θ (s i) A B z ∧
    (∀ x, target loc x ∈ A.map (node V C i) ↔ x ∈ U i) ∧
    (∀ x, target loc x ∈ B.map (node V C i) ↔ x ∈ W i) ∧
    (A.card:ℝ) ≤ b ∧ (B.card:ℝ) ≤ b

omit [Fintype V] in
theorem route_image {C : I → Type} (f : ∀ i, V → C i)
    (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (i : I) (A : Finset (C i)) (U : Finset V)
    (sub : U ⊆ S i) (ok : ∀ x ∈ S i, f i x ∈ A ↔ x ∈ U) (x : V) :
    target (route S f dis) x ∈ A.map (node V C i) ↔ x ∈ U := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := mem_map.mp h
    have q := (target_right (route S f dis) x ⟨i,a⟩).mp eq.symm
    obtain ⟨hx,rfl⟩ := (route_some S f dis i a x).mp q
    exact (ok x hx).mp ha
  · intro h
    refine mem_map.mpr ⟨f i x,(ok x (sub h)).mpr h,?_⟩
    exact ((target_right (route S f dis) x ⟨i,f i x⟩).mpr
      ((route_some S f dis i _ x).mpr ⟨sub h,rfl⟩)).symm

theorem place (before : Before G S p θ)
    (parts : ∀ i, paired i → S i = U i ∪ W i)
    (plans : ∀ i, LocalPlan G (S i) (U i) (W i) (paired i) (s i) p θ b) :
    ∃ (C F : I → Type) (_ : ∀ i, Fintype (C i)) (_ : ∀ i, Fintype (F i))
      (loc : V → Option (Σ i, C i)) (_ : Separate G loc) (H : ∀ i, Graph (C i) (F i)),
      Placement G S U W paired s p θ b loc H := by
  unfold LocalPlan at plans
  choose C fin f F inst H ok using plans
  let : ∀ i, Fintype (C i) := fin
  let : ∀ i, Fintype (F i) := inst
  let loc := route S f before.apart
  have sep : Separate G loc := route_separate G S f before.apart (fun i => (ok i).1)
  have weight (i) : load G loc i = sumAt G (S i) (f i) :=
    funext (route_load G S f before.apart i)
  refine ⟨C,F,fin,inst,loc,sep,H,route_part S f before.apart,route_stays S f before.apart,
    ?_,fun i => (ok i).2.2.1,?_⟩
  · intro i
    rw [weight]
    exact (ok i).2.1
  · intro i pair
    obtain ⟨A,B,z,h,agree,left,right⟩ := (ok i).2.2.2 pair
    refine ⟨A,B,z,by rw [weight]; exact h,?_,?_,left,right⟩
    · exact route_image f before.apart i A _ (by rw [parts i pair]; exact subset_union_left)
        (fun x hx => (agree x hx).1)
    · exact route_image f before.apart i B _ (by rw [parts i pair]; exact subset_union_right)
        (fun x hx => (agree x hx).2)

end
end MultiTotal.Side
