import MultiRestore.Tests
import MultiRestore.Rates
import MultiRestore.Choose

/-! The tests are fixed before the matchings. The misses, and
therefore the demands for erasures, are known only afterwards. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {R : Finset V} {T : Finset (Request V E)} {A D : Finset E}
    {d N q μ g p : ℕ} {γ : ℝ} {m : V → ℕ}

def recv (D : Finset E) (Y : Finset V) : Request V E := ⟨Y,D,false⟩

def ceiling (N : ℕ) (γ : ℝ) := 2002*(N:ℝ) + 159/γ + 1

structure Scale (d N q μ g p : ℕ) (γ : ℝ) : Prop where
  dp : 0 < d
  np : 0 < N
  gp : 0 < γ
  qd : q ≤ d
  low : γ*d/3 ≤ 3*(g:ℝ)/4
  small : rate d N q μ γ ≤ 1
  can : CanChoose p d (ceiling N γ)

structure Family (G : Graph V E) (D : Finset E) (R : Finset V)
    (T : Finset (Request V E)) (d N μ g p : ℕ) : Prop where
  deg : ∀ x, (G.star D x).card ≤ d
  reps : ∀ x, x ∉ R → ((G.star D x).card:ℝ) ≤ 0.005*g
  mult : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y ∩ D).card ≤ μ
  single : ∀ x, recv D {x} ∈ T
  names : ∀ J ∈ T, J.names ⊆ D
  size : ∀ J ∈ T, J.Y.card*(d+1) ≤ d^p
  load : ∀ x, (T.filter fun J => x ∈ J.Y).card*(d+1) ≤ d^p
  kind : ∀ J ∈ T, (∃ Y ⊆ R, J = recv D Y ∧ Y.card ≤ 2002*N*d) ∨
    (J.volume G : ℝ) ≤ (d:ℝ)^2+d

structure Demand (G : Graph V E) (R : Finset V)
    (T : Finset (Request V E)) (m : V → ℕ) (d N q : ℕ) : Prop where
  off : ∀ x, x ∉ R → m x = 0
  small : ∀ x, m x ≤ d
  point : ∀ x, (m x:ℝ) ≤ 18*err d
  miss : upper m (tests G R T d) ((q:ℝ)/((N:ℝ)*d)) (17*err d)

theorem Scale.pos (s : Scale d N q μ g p γ) : 0 < 3*(g:ℝ)/4 := by
  have gp := s.gp
  have dp := s.dp
  exact lt_of_lt_of_le (by positivity) s.low

end
end MultiTotal.Restore
