import MultiRecolor.Host
import MultiLate.ContactChange

/-! No incidence at a live vertex is lost. At a paired vertex the
split bound on the active degree counts the surviving original names. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

variable {G P Q}

omit [Fintype K] in
theorem ReserveSetting.live_degree (a : ReserveSetting G P Q A B S θ η γ t k)
    (host : ∀ x, (H).deg x = d) (x : ↥(X)) (hx : x ∈ S) : (H₀).deg x = d := by
  have vis : x.val ∈ live G P N d := a.live_eq ▸ mem_map.mpr ⟨x,hx,rfl⟩
  have all : narrow (H) (X) univ = univ := by ext; simp
  have hit := live_card G P Q univ x vis
  rw [all] at hit
  exact hit.trans (host x.val)

omit [Fintype K] in
theorem ReserveSetting.off_live (a : ReserveSetting G P Q A B S θ η γ t k)
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) :
    original G P N d x ∉ S := by
  intro hit
  have vis : (Sum.inl x : G.PadVertex P N d) ∈ live G P N d := by
    rw [← a.live_eq]
    exact mem_map.mpr ⟨original G P N d x,hit,rfl⟩
  exact hi ((mem_live G P).mp vis i ((block_pad G P _ _).mpr (block_original G P N d hx)))

omit [Fintype K] in
theorem ReserveSetting.paired_split (a : ReserveSetting G P Q A B S θ η γ t k)
    (data : Prepared G P Q R A B S η γ t k) : SplitAtPairs G P Q R γ := by
  unfold Prepared at data
  intro i hi x hx
  let v := original G P N d x
  obtain ⟨y,hy⟩ := a.zones.cover v (a.off_live hi hx)
  have bd : |(((H₀).star (narrow (H) (X) R) v).card : ℝ) -
      γ / 4 * originalDegree G P N d v| ≤ 6 := by
    rcases mem_union.mp hy with left | right
    · exact (data.pairs y).left.split v left
    · exact (data.pairs y).right.split v right
  rw [paired_narrow_card G P Q a.pads R hi hx (show v.val = .inl x from rfl)] at bd
  exact bd

theorem Common.paired_split (c : Common G P Q A B S R R' F θ η γ t ε j k r) :
    SplitAtPairs G P Q R' γ :=
  c.setting.paired_split c.final

end
end MultiTotal.Stage
