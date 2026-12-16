import MultiSelected.EndsPaint
import MultiSelected.Waiting
import TotalColoring.WaitingTests

/-! The retained family of a single run predicts a proper partial
labeling. A site with no predicted label is still waiting in the test
restricted to sites with no transfer label. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

private theorem waiting_member {V C I : Type} {n : ℕ} (S : Finset V)
    (ends : C → Finset V) (Y : I → Finset (Site V C n)) (i : I) (v : V)
    (hit : Sum.inl v ∈ Y i) (live : v ∈ S) (out : ∀ c, v ∉ ends c) :
    Sum.inl v ∈ waitingTests S ends Y i :=
  mem_filter.mpr ⟨hit, v, live, rfl, out⟩

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Multilink G X A j w θ B}
    {T : (D.multiMenu h).Parameters R} {F : D.Zones b} {H : Transfers V C}
    {Y : I → Finset (Site V C n)} {U : J → Finset (Trial V C n)} {k : J → ℕ}
    {ends : C → Finset V} {weight : P → V → ℝ} {ν θ' : ℝ} {K : Trial V C n → Prop}

theorem multi_covered_iff (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R) (keep : Trial V C n → Run (Trial V C n) R → Prop)
    (z : Run (Trial V C n) R) {x : V} (hx : x ∈ S) :
    (D.multiProcess h T).covered keep (.inl x) z ↔ ∃ p, keep p z ∧ RealEnd S p x := by
  constructor
  · rintro ⟨p,hp,hk⟩
    refine ⟨p,hk,hx,?_⟩
    have e : Sum.inl x ∈ ({first p, last S p} : Finset (Site V C n)) :=
      (mem_filter.mp hp).2
    rw [mem_insert, mem_singleton] at e
    rcases e with a | b
    · exact Or.inl (Sum.inl.inj a)
    · unfold last at b
      split at b
      · exact Or.inr (Sum.inl.inj b)
      · exact (Sum.inl_ne_inr b).elim
  · rintro ⟨p,hk,he⟩
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, (D.multi_realEnd_mem h T he).1⟩, hk⟩

theorem MultiRun.separated (run : D.MultiRun h T F H Y U k ends weight ν θ' K)
    (s : D.Screen) (eq : s.near = MultiTotal.First.Contacts.near G d θ X A j)
    (guardEnd : H.ends = D.multi_protectEnds h ends)
    (dis : Pairwise fun i j => Disjoint (ends i) (ends j))
    (ind : ∀ c, ∀ v ∈ ends c, ∀ y ∈ ends c, v ≠ y → y ∉ s.near v) :
    D.MultiSeparated h T (predicted S (fun c x => x ∈ ends c) K) := by
  obtain ⟨pack,table,z,keep,same,_,good,sel,_⟩ := run
  subst K
  exact D.multi_separated_switch h T _ z pack
    (D.multi_protect_pre h T H ends s eq guardEnd dis ind) sel
    (fun p hp => (mem_filter.mp (good.opened p hp).1).2)

theorem MultiRun.light (run : D.MultiRun h T F H Y U k ends weight ν θ' K)
    (tiny : ∀ s v, weight s v ≤ θ') (previous : ∀ c s, ∑ x ∈ ends c, weight s x ≤ ν)
    (c : C) (s : P) :
    (∑ x ∈ S.filter (predicted S (fun c x => x ∈ ends c) K c), weight s x) ≤ 2*ν := by
  obtain ⟨_,table,z,keep,same,_,_,_,_,nn,t,le,pos,load⟩ := run
  subst K
  have prior (g : V → Prop) (sub : ∀ x, g x → x ∈ ends c) : (∑ x ∈ S.filter g,
      if weight s x ≤ θ' then weight s x else 0) ≤ ν := by
    simp only [ite_eq_left (tiny s _)]
    exact (sum_le_sum_of_subset_of_nonneg (fun x hx => sub x (mem_filter.mp hx).2)
      (fun x _ _ => nn s x)).trans (previous c s)
  simpa only [ite_eq_left (tiny s _)] using
    multi_switch_light (fun c x => x ∈ ends c) keep z weight nn le pos c s
      (prior _ (fun _ hx => hx)) (load c s)

theorem MultiRun.waiting (run : D.MultiRun h T F H Y U k ends weight ν θ' K)
    (i : I) (Y₀ : Finset Z) (incl : Y₀ ⊆ X)
    (eq : Y i = Y₀.map (j.trans (embed V C (Route V n)))) :
    ((Y₀.filter fun x => labelOf (predicted S (fun c v => v ∈ ends c) K) (j x) = none).card : ℝ)
      < T.epsilon * d := by
  obtain ⟨_,table,z,keep,same,_,good,_⟩ := run
  subst K
  let e := j.trans (embed V C (Route V n))
  rw [← card_map e]
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (good.waiting i)
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  obtain ⟨inside,empty⟩ := mem_filter.mp hx
  have live := h.incl x (incl inside)
  have no := (labelOf_none _ _).mp empty
  refine mem_filter.mpr ⟨?_,?_⟩
  · refine waiting_member S ends Y i (j x) ?_ live (fun c hc => no c (.inl hc))
    rw [eq]
    exact mem_map.mpr ⟨x,inside,rfl⟩
  · intro covered
    obtain ⟨p,hp,he⟩ := (D.multi_covered_iff h T keep z live).mp covered
    exact no p.1 (.inr ⟨p,hp,rfl,he⟩)

theorem MultiRun.test_waiting
    (run : D.MultiRun h T F H (tests C n j X G (constraint G d θ X A)) U k ends weight ν θ' K)
    (x : Z) (i : Bool) :
    (((X.filter ((if i then G else constraint G d θ X A).Adj x)).filter fun y =>
      labelOf (predicted S (fun c v => v ∈ ends c) K) (j y) = none).card : ℝ)
      < T.epsilon * d :=
  run.waiting (i,x) _ (filter_subset _ _) rfl

end
end TotalColoring.Oriented.System
