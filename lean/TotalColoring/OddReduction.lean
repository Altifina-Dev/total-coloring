import TotalColoring.OddFirst
import TotalColoring.OddSampleSet
import TotalColoring.OddTestLoad

/-! The two matchings and the sample exist uniformly for all odd
degrees above one threshold, independently of the size of the host. -/

namespace TotalColoring.EvenHost

open Finset
open scoped Classical
noncomputable section

def Admits {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (d : ℕ) (L : ℝ)
    (T : Finset (Finset V)) : Prop :=
  ∃ (M : SimpleGraph V) (_ : DecidableRel M.Adj) (X W : Finset V)
    (f : ↥X ↪ V) (h : Representatives G X W f),
    M ≤ G ∧ (∀ x, M.degree x = if x ∈ X then 0 else 1) ∧ Reduced M d L T h

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : I → Type} [∀ i, Fintype (B i)] {d : ℕ} {L β : ℝ}

theorem Sampling.admits (D : Sampling d (2002 * L)) (odd : Odd d) (large : 37 ^ 8 ≤ d)
    (hl : 1 ≤ L) (reg : G.IsRegularOfDegree d)
    (E : ∀ i, B i ↪ V) (sep : Host.Separate E)
    (order : ∀ i, (Fintype.card (B i) : ℝ) ≤ 2001 * L * d) :
    Admits G d L (tests G E) := by
  have hd : 1 ≤ d := le_trans (by decide) large
  obtain ⟨M, dec, X, sub, first, miss⟩ := D.first_matching (by linarith only [hl]) reg hd
  let _ := dec
  have size := test_size E hl reg order
  obtain ⟨W, sample⟩ := D.sample_set hd _ size (test_load E reg hd sep)
  have ep : 0 ≤ error d := by unfold error; positivity
  obtain ⟨f, h, done'⟩ := reduce_odd odd large hl reg sub first
    (fun x => (miss x).trans (by linarith only [ep])) (neighborhood E) size sample
  exact ⟨M, dec, X, W, f, h, sub, first, done'⟩

theorem odd_hosts (L : ℝ) (hl : 1 ≤ L) :
    ∃ N : ℕ, ∀ d ≥ N, Odd d →
      ∀ {V I : Type} [Fintype V] [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj]
        (P : Host.Parts I V) (R : P.Rows G L d) (β : ℝ), P.Realized G R β →
          Admits (P.host G R) d L (tests (P.host G R) (P.embed G L d)) := by
  obtain ⟨N, ready⟩ := sampling_threshold (2002 * L) (by linarith only [hl])
  refine ⟨max N (37 ^ 8), ?_⟩
  intro d hd odd V I _ _ G _ P R β host
  obtain ⟨hn, large⟩ := max_le_iff.mp hd
  exact Sampling.admits (ready d hn) odd large hl host.regular (P.embed G L d)
    (P.separate G L d) host.order

end
end TotalColoring.EvenHost
