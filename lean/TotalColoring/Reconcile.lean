import TotalColoring.FlowSettings
import TotalColoring.Reassemble
import TotalColoring.RetightFirst
import TotalColoring.RetightPair
import TotalColoring.Relarge

/-! A common choice of the constants and one exterior coloring for all
three families of retained subgraphs. -/

namespace TotalColoring

open Host Extraction
open scoped Classical

theorem exterior_coloring : ExteriorColoring := by
  obtain ⟨a,allow⟩ := placement_allowances
  obtain ⟨w,L,s,ε,h⟩ := exterior_settings allow
  obtain ⟨α,wide,small⟩ := relarge_scale a allow.large h.large h.sp
  refine ⟨a,w,L,ε,α,h.wp,h.step,h.large,h.ep,h.fit,allow.cap,h.fine,wide.positive,?_⟩
  intro K J σ ρ scales
  obtain ⟨D₁,place⟩ := h.placement
  obtain ⟨D₂,paint⟩ := h.paint α wide.positive small ρ scales.start
  obtain ⟨D₃,tight⟩ := retight_scale (a := a) h.wp h.step h.ep h.tiny allow.thin
  obtain ⟨D₄,large⟩ := a.relarge_bound J
  refine ⟨max (max D₁ D₂) (max D₃ D₄),?_⟩
  intro d V _ G _ hd _ _ reg A P parts data
  simp only [max_le_iff] at hd
  obtain ⟨⟨d₁,d₂⟩,d₃,d₄⟩ := hd
  obtain ⟨B⟩ := paint d d₂ G reg data
  have t := tight d d₃
  exact data.assemble B (place d d₁) (data.retight_first B reg t)
    (data.retight_pair B reg t) (fun W empty R => data.relarge reg wide (large d d₄) W empty R B)

end TotalColoring
