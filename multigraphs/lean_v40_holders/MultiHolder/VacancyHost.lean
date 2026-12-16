import MultiHolder.Vacancy
import MultiHolder.Menu
import MultiTransfer.Start
import MultiPath.Estimates
import MultiCut.Origin
import TotalColoring.RouteSelection

/-!
# Vacancy estimates on the actual paths

At a real site the absent colors are exactly the colors starting a
transfer there. The returned matching names have both endpoints active,
so this count agrees with the number of misses on the padded host.
-/

namespace TotalColoring.Oriented.System

open Finset Selection
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (link : D.Multilink G X A j w θ B)

theorem multiSimple : ∀ p, (D.multiMenu link).full p ≠ 0 →
    (D.multiMenu link).a p ≠ (D.multiMenu link).b p :=
  D.distinct

theorem multiMissing (x : V) (hx : x ∈ S) :
    (D.multiMenu link).missedAt (.inl x) = D.absent x := by
  classical
  ext c
  rw [MenuData.missedAt, absent, mem_filter, mem_filter]
  exact and_congr_right (fun _ => D.missed_iff c x hx)

theorem multiFew (few : ∀ x ∈ S, ((D.absent x).card : ℝ) ≤ MultiTotal.Stage.allowance d) :
    ∀ x ∈ (D.multiMenu link).real, (((D.multiMenu link).missedAt x).card : ℝ) ≤
      (D.multiMenu link).degree ^ ((4 : ℝ) / 5) := by
  intro u hu
  change u ∈ S.map (embed V C (Route V n)) at hu
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
  change (((D.multiMenu link).missedAt (.inl x)).card : ℝ) ≤ MultiTotal.Stage.allowance d
  rw [D.multiMissing link x hx]
  exact few x hx

end
end TotalColoring.Oriented.System

namespace MultiTotal

open Finset TotalColoring.Oriented
open scoped Classical
noncomputable section

theorem Walk.PathEstimates.absent_count {V E I C : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    {G : Graph V E} {U : C → Finset E} {R F : Finset E} {A B : I → Finset V}
    {S : Finset V} {u z γ cap τ : ℝ} {d m : ℕ} {D : System C S m (cap / d) τ}
    (spec : Walk.PathEstimates G U R F A B S u z γ d D) (x : V) (hx : x ∈ S) :
    (D.absent x).card = TotalColoring.Flow.startCount (Walk.misses G U S) x := by
  unfold System.absent TotalColoring.Flow.startCount
  apply congrArg Finset.card
  ext c
  rw [mem_filter, mem_filter, (spec.names.2.2 c).2.2.2]
  simp [Walk.misses, Walk.matchGood, hx]

namespace Stage

open Graph TotalColoring.Host Protect Walk

private theorem count_at_site {V E C : Type} [Fintype C] [Fintype E] [DecidableEq E]
    (G : Graph V E) (X : Finset V) [DecidableEq (↥X)] (U : C → Finset E)
    (S : Finset (↥X)) (inside : ∀ i, U i ⊆ G.inside X) (x : X) (hx : x ∈ S) :
    TotalColoring.Flow.startCount (Walk.misses (induced G X)
      (fun i => narrow G X (U i)) S) x = Round.missed G U x.val := by
  unfold TotalColoring.Flow.startCount Round.missed
  apply congrArg Finset.card
  ext i
  simp only [Walk.misses, mem_filter, and_iff_right hx]
  rw [narrow_some G X (inside i) x, not_nonempty_iff_eq_empty]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k m : ℕ} (Q : G.PadGraphs P N d)
    {γ η t L θ ε z cap τ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {G P Q} {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {U : Fin r → Finset (G.padHost P Q).EdgeType}
    {D : System (Fin r) S m (cap / d) τ}

variable (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (ok : Joint G P Q (active G P N d) A B S
      (assign S (coreMass (induced (G.padHost P Q) (active G P N d))
        (narrow (G.padHost P Q) (active G P N d) R) A B (k : ℝ)) ε)
      (G.liftNames P Q F) R' r h k γ η L U)
    (spec : PathEstimates (induced (G.padHost P Q) (active G P N d))
      (fun i => narrow (G.padHost P Q) (active G P N d) (U i))
      (narrow (G.padHost P Q) (active G P N d) R')
      (narrow (G.padHost P Q) (active G P N d) (G.liftNames P Q F)) A B S k z γ d D)

include c ok spec

set_option maxHeartbeats 1000000 in
theorem Common.absent_bound (x : ↥(active G P N d)) (hx : x ∈ S) :
    ((D.absent x).card : ℝ) ≤ allowance d := by
  have live_x : x.val ∈ live G P N d := by
    rw [← c.setting.live_eq]
    exact mem_map.mpr ⟨x, hx, rfl⟩
  rw [spec.absent_count x hx]
  refine le_trans (Nat.cast_le.mpr ?_) (ok.misses.1 _ live_x)
  obtain ⟨C,J,dec,_,_,_,T,_,_,_,_,_,_,_,a,_,back,_⟩ := ok
  exact (count_at_site (G.padHost P Q) (active G P N d) U S back.inside x hx).le

variable [DecidableRel G.underlying.Adj] {O : Finset V} {W : Finset (Finset V)}
    {w scale b : ℝ} {s : ℕ}

set_option maxHeartbeats 1500000 in
theorem Common.vacancy
    (link : D.Multilink G.underlying O W (original G P N d) w scale b)
    (T : (D.multiMenu link).Parameters s)
    (steps : ((D.multiMenu link).toVacancyData T).SmallSteps)
    (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * r / d = 1 - T.epsilon / 8) :
    ∃ B, Holder.Vacancy (D.multiMenu link) T B := by
  refine Holder.claim_10_2_of_misses _ T steps (D.multiSimple link) htau ?_
    (D.multiFew link (c.absent_bound ok spec))
  rw [Fintype.card_fin]
  exact endtime

end Stage
end
end MultiTotal
