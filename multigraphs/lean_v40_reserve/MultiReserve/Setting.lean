import MultiReserve.Side
import MultiReserve.Live
import MultiReserve.Size

/-! Common geometry for the two reserves. The classes are specified
using the initial one. Its restriction after exchanges has the same
boundary weights and the required lower bound on live degrees. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}

structure ReserveSetting (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (θ η γ t : ℝ) (k : ℕ) : Prop where
  reg : ∀ x, G.deg x = d
  bounds : G.PadBounds P N d
  geom : G.Geometry P N d θ η
  nonempty : ∀ i, P.opposite i ≠ i → (P.part i).Nonempty
  pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i)
  gm : G.mu ≤ 2
  hm : (H).mu ≤ 2
  zones : Zones A B S
  live_eq : S.map (put (X)) = live G P N d
  sides : Sides G P (X) A B
  scale : BoundaryScale d N γ η k
  tp : 0 < t
  tl : t ≤ 1
  ll : 1 ≤ (Real.log d)^2
  room : ((N:ℝ) + 2) * t * γ ≤ (Real.log d)^2

def Prepared (R : Finset (H).EdgeType) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (η γ t : ℝ) (k : ℕ) : Prop :=
  ReserveData (H₀) (narrow (H) (X) R) (originalDegree G P N d) A B S
    d N γ η k t ((Real.log d)^2)

variable {G P Q} (s : ReserveSetting G P Q A B S θ η γ t k)

include s

theorem ReserveSetting.prepare (sp : SplitAtPairs G P Q R γ)
    (row : ∀ x : ↥(X), x.val ∈ live G P N d →
      k - (1 + 64 * (Real.log d)^2 / (t * γ)) ≤
        (((H₀).star (narrow (H) (X) R) x).card : ℝ) ∧
      (((H₀).star (narrow (H) (X) R) x).card : ℝ) ≤ k) :
    Prepared G P Q R A B S η γ t k := by
  refine ⟨s.scale, s.tp, s.tl, s.ll, s.room, s.zones, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨i,hi,ha,hb⟩ := s.sides a
    exact reserve_pair G P Q s.pads s.bounds s.geom s.reg s.scale.dp sp hi
      (G.paired_width P s.bounds s.gm i hi (s.nonempty i hi)) ha hb
  · intro x y
    exact (card_le_card inter_subset_right).trans (((H₀).bundle_le x y).trans
      ((induced_mu (H) (X)).trans s.hm))
  · intro x hx
    apply row x
    rw [← s.live_eq]
    exact mem_map.mpr ⟨x,hx,rfl⟩

theorem ReserveSetting.initial (sp : SplitAtPairs G P Q R γ)
    (degree : ∀ x, ((H).star R x).card = k ∨ ((H).star R x).card + 1 = k) :
    Prepared G P Q R A B S η γ t k := by
  apply s.prepare sp
  intro x hx
  rw [live_card G P Q R x hx]
  have cost : 0 ≤ 64 * (Real.log d)^2 / (t * γ) := by
    have := s.tp
    have := s.scale.gp
    positivity
  rcases degree x.val with a | a
  · rw [a]
    exact ⟨by linarith, le_rfl⟩
  · rw [← a, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

theorem ReserveSetting.final (sp : SplitAtPairs G P Q R γ)
    (first : FirstProperty G P Q F R R' j k (t * γ)) :
    Prepared G P Q R' A B S η γ t k :=
  s.prepare (split_preserved G P Q sp first) (live_bounds G P Q first)

end
end MultiTotal.Stage
