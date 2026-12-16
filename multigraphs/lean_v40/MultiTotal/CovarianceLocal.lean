import MultiTotal.Rounds
import TotalColoring.SelectionCovariance

/-!
# From a change at one coordinate to agreement on an open neighborhood

Replace coordinates successively. Every intermediate run uses one of
the original two values at each object. Thus an influence path in any
one replacement stays inside the same set of open objects.
-/

namespace MultiTotal.Covariance

open Finset TotalColoring.Selection
open scoped Classical

variable {Q A H : Type}

/-- Local influence of histories, with simple paths as in Lemma 2.7. -/
def Influence (adj : Q → Finset Q) (opened : Q → A → Prop) (n : ℕ)
    (h : (Q → A) → Q → H) : Prop :=
  ∀ i x y, (∀ q, q ≠ i → x q = y q) → ∀ p, h x p ≠ h y p →
    Rounds.Reach (fun a b => b ∈ adj a) (fun q => opened q (x q) ∨ opened q (y q)) i p n

def Observes (h : (Q → A) → Q → H) (U : Finset Q) (f : (Q → A) → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ U, h x p = h y p) → f x = f y

theorem reach_link {adj : Q → Finset Q} {O live : Q → Prop} {a b : Q} {n : ℕ}
    (symm : ∀ i j, j ∈ adj i → i ∈ adj j)
    (open_in : ∀ q, O q → live q)
    (reach : Rounds.Reach (fun i j => j ∈ adj i) O a b n) :
    Link adj live n b a := by
  obtain ⟨B, m, path, le⟩ := reach
  have link : Link adj live m b a := by
    clear le
    induction path with
    | start ha => exact .here (open_in _ ha)
    | step _ edge _ hb ih => exact .step (open_in _ hb) (symm _ _ edge) ih
  simpa only [Nat.add_sub_of_le le] using link.grow (n - m)

variable [Fintype Q] (S : Schedule Q A) {n : ℕ} {h : (Q → A) → Q → H}

/-- The values on the open neighborhood determine all the observed histories. -/
theorem neighborhood (influence : Influence S.adj S.opened n h)
    (live : Q → Prop) (U : Finset Q) (x y : Q → A)
    (covers : S.Covers live x y)
    (agree : ∀ i, S.near live n U i → x i = y i) :
    ∀ p ∈ U, h x p = h y p := by
  suffices aux : ∀ F : Finset Q, ∀ a b : Q → A, (∀ q ∉ F, a q = b q) →
      S.Covers live a b → (∀ i, S.near live n U i → a i = b i) →
        ∀ p ∈ U, h a p = h b p by
    exact aux univ x y (by simp) covers agree
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro a b same _ _ p _
    have eq : a = b := funext fun q => same q (notMem_empty _)
    rw [eq]
  | @insert i F _ ih =>
    intro a b same cv ag p hp
    let c := Function.update a i (b i)
    have ci : c i = b i := Function.update_self ..
    have ca (q : Q) (ne : q ≠ i) : c q = a q := Function.update_of_ne ne _ _
    have cc (q : Q) (ho : S.opened q (c q)) : live q := by
      by_cases ne : q = i
      · subst q
        exact cv i (Or.inr (ci ▸ ho))
      · exact cv q (Or.inl (ca q ne ▸ ho))
    have first : h a p = h c p := by
      by_contra changed
      have reach := influence i a c (fun q ne => (ca q ne).symm) p changed
      have link := reach_link S.symm (live := live)
        (fun q ho => ho.elim (fun hq => cv q (Or.inl hq)) (cc q)) reach
      have eq : a = c := by
        funext q
        by_cases ne : q = i
        · subst q
          exact (ag i ⟨p, hp, link⟩).trans ci.symm
        · exact (ca q ne).symm
      exact changed (congrArg (fun z => h z p) eq)
    refine first.trans (ih c b ?_ ?_ ?_ p hp)
    · intro q nq
      by_cases ne : q = i
      · exact ne.symm ▸ ci
      · exact (ca q ne).trans (same q (fun hq => (mem_insert.mp hq).elim ne nq))
    · exact fun q ho => ho.elim (cc q) (fun hq => cv q (Or.inr hq))
    · intro q hq
      by_cases ne : q = i
      · exact ne.symm ▸ ci
      · exact (ca q ne).trans (ag q hq)

theorem exchange_value (influence : Influence S.adj S.opened n h)
    {U V : Finset Q} {f g : (Q → A) → ℝ}
    (hf : Observes h U f) (hg : Observes h V g) (z : Copies Q A)
    (apart : ¬S.joined (2 * n) U V z) :
    f (S.exchange n U z).1 * g (S.exchange n U z).1 = f z.1 * g z.2 := by
  have opened (q : Q) : S.opened q ((S.exchange n U z).1 q) → S.either z q := by
    rw [← S.exchange_either n U z]
    exact Or.inl
  have first := hf (S.exchange n U z).1 z.1
    (neighborhood S influence (S.either z) U _ _
      (fun q hq => hq.elim (opened q) Or.inl) (fun q hq => by simp [Schedule.exchange, hq]))
  have second := hg (S.exchange n U z).1 z.2
    (neighborhood S influence (S.either z) V _ _
      (fun q hq => hq.elim (opened q) Or.inr) (by
        intro q hq
        have far : ¬ S.near (S.either z) n U q := by
          rintro ⟨a, ha, aq⟩
          obtain ⟨b, hb, bq⟩ := hq
          rw [two_mul] at apart
          exact apart ⟨a, ha, b, hb, aq.append (bq.reverse S.symm)⟩
        simp [Schedule.exchange, far]))
  rw [first, second]

end MultiTotal.Covariance
