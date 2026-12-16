import MultiSplit.Fraction
import MultiSplit.Halve
import MultiSplit.Queries
import MultiSplit.Orientation

/-!
Select the ordinary edges in Lemma 14.2. The vertices in X
already have the prescribed degree. All remaining conditions
on edges leaving X can enter through the linear tests.
-/

namespace MultiTotal.Division

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I T : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T]
  {d k N n : ℕ} {s K : ℝ} (G : Graph V E)

theorem ordinary {F : Finset E} {m : ℕ}
    (sc : Scale (Fintype.card I) d k N s n) (reg : ∀ x, (G.star F x).card ≤ k)
    (X : Finset V) (full : ∀ x ∈ X, (G.star F x).card = k)
    (lab : V → E → I) (w : T → E → ℝ) (kn : 0 ≤ K)
    (sparse : ∀ e ∈ F, ∑ i, |w i e| ≤ K)
    (zero : ∀ e ∈ F, inSet G X e → ∀ i, w i e = 0)
    (kp : 0 < k) (even : Even k) (me : Even m) (mk : m ≤ k) :
    ∃ U ⊆ F, (∀ x ∈ X, (G.star U x).card = m) ∧
      (∀ i, |(∑ e ∈ U, w i e) - ((m:ℝ)/k) * ∑ e ∈ F, w i e| ≤ 4*K+1) ∧
      (∀ x ∈ X, ∀ i, |(classCount G lab U x i : ℝ) -
        ((m:ℝ)/k) * (classCount G lab F x i : ℝ)| ≤ 3) ∧
      ∀ S ⊆ X, S.card ≤ N →
        |mass U (inSet G S) - ((m:ℝ)/k) * mass F (inSet G S)| ≤ 3 * err k * S.card := by
  obtain ⟨l,r,ends,regular⟩ := orient_full G reg even
  have sp := zero_le_one.trans sc.one
  have nn (t : Queries T I X N) : 0 ≤ cost X N K s t := by
    rcases t with _ | ⟨x,i⟩ | S <;> simp only [cost] <;> positivity
  have half (A) (sub : A ⊆ F) (ev : ∀ x ∈ X, Even (row l A x).card ∧ Even (row r A x).card) :
      ∃ U ⊆ A, (∀ x ∈ X, 2 * (row l U x).card = (row l A x).card ∧
        2 * (row r U x).card = (row r A x).card) ∧ ∀ t,
        |(∑ e ∈ U, weight G X lab w N t e) - (∑ e ∈ A, weight G X lab w N t e) / 2| ≤
          cost X N K s t := by
    have cap (x) : (G.star A x).card ≤ k :=
      (card_le_card (show G.star A x ⊆ G.star F x from
        fun _ h => G.mem_star.mpr ⟨sub (G.mem_star.mp h).1,(G.mem_star.mp h).2⟩)).trans (reg x)
    obtain ⟨U,hu,rows,tests,classes,inside⟩ := halve G sc cap X l r ends ev lab w kn
      (fun e he => sparse e (sub he)) (fun e he => zero e (sub he))
    refine ⟨U,hu,rows,?_⟩
    rintro (t | ⟨x,i⟩ | S)
    · exact tests t
    · rw [weight_label,weight_label]
      exact classes x x.property i
    · rw [weight_inside,weight_inside]
      exact inside S S.property.1 S.property.2
  have kp' : 0 < (k:ℝ) := by exact_mod_cast kp
  have kh : 2 * (k/2) = k := by have := Nat.even_iff.mp even; omega
  have mh : 2 * (m/2) = m := by have := Nat.even_iff.mp me; omega
  have eq : ((m:ℝ)/k) * ((k/2 : ℕ):ℝ) = ((m/2 : ℕ):ℝ) := by
    have a : 2 * ((k/2 : ℕ):ℝ) = k := by exact_mod_cast kh
    have b : 2 * ((m/2 : ℕ):ℝ) = m := by exact_mod_cast mh
    rw [div_mul_eq_mul_div,div_eq_iff kp'.ne',← b,← a]
    ring
  obtain ⟨U,sub,rows,tests⟩ := fraction F l r X (fun _ => m / 2) (weight G X lab w N)
    (cost X N K s) nn half (by positivity : 0 ≤ (m:ℝ)/k)
    ((div_le_one kp').mpr (by exact_mod_cast mk)) (by
      intro x hx
      obtain ⟨a,b⟩ := regular x (full x hx)
      rw [a,b]
      exact ⟨eq,eq⟩)
  refine ⟨U,sub,?_,?_,?_,?_⟩
  · intro x hx
    rw [row_add G ends U,(rows x hx).1,(rows x hx).2]
    omega
  · intro i
    have h := tests (.inl i)
    simp only [weight,cost] at h
    linarith only [h]
  · intro x hx i
    have h := tests (.inr (.inl (⟨x,hx⟩,i)))
    rw [weight_label,weight_label] at h
    exact h.trans (by unfold cost; norm_num)
  · intro S hs size
    rcases S.eq_empty_or_nonempty with rfl | ne
    · have eq (A : Finset E) : part G A ∅ = ∅ := by ext e; simp [part,inSet]
      simp only [mass_part,eq,card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero,le_refl]
    have h := tests (.inr (.inr ⟨S,hs,size⟩))
    rw [weight_inside,weight_inside] at h
    rw [err_fourth sc.one sc.scale]
    have pos : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr ne
    refine h.trans ?_
    simp only [cost]
    linarith only [mul_le_mul_of_nonneg_right sc.classes (Nat.cast_nonneg (α := ℝ) S.card),pos]

end
end MultiTotal.Division
