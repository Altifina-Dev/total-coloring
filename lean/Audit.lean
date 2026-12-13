import TotalColoring
import Lean.Util.CollectAxioms

open SimpleGraph

/-- Check the target against the ordinary vertex and edge coloring formulation. -/
example : TotalColoring.LargeDegreeBound ↔
    ∃ D : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D ≤ G.maxDegree →
        ∃ (vertex : G.Coloring (Fin (G.maxDegree + 2)))
          (edge : G.lineGraph.Coloring (Fin (G.maxDegree + 2))),
          ∀ (e : G.edgeSet) (v : Fin n), v ∈ (e : Sym2 (Fin n)) → vertex v ≠ edge e := by
  constructor
  · rintro ⟨D, bound⟩
    refine ⟨D, ?_⟩
    intro n G _ hd
    obtain ⟨C⟩ := bound n G hd
    exact ⟨C.vertex, C.edge, C.compatible⟩
  · rintro ⟨D, bound⟩
    refine ⟨D, ?_⟩
    intro n G _ hd
    obtain ⟨v, e, h⟩ := bound n G hd
    exact ⟨⟨v, e, h⟩⟩

#print axioms TotalColoring.bound_iff_connected_regular
#print axioms TotalColoring.finite_bound_of_boundary_construction
#print axioms TotalColoring.bound_of_remaining
#print axioms TotalColoring.bound_of_vertices
#print axioms TotalColoring.StoppedWalk.JumpData.discard_heavy
#print axioms TotalColoring.Extraction.dense_cores
#print axioms TotalColoring.StoppedWalk.JumpData.accepted_lower
#print axioms TotalColoring.StoppedWalk.vertex_load
#print axioms TotalColoring.Selection.Incidence.prefix_covariance
#print axioms TotalColoring.Extraction.exists_extraction
#print axioms TotalColoring.StoppedWalk.JumpData.path_valid
#print axioms TotalColoring.StoppedWalk.JumpData.edge_use
#print axioms TotalColoring.Selection.VacancyData.exists_process
#print axioms TotalColoring.Paint.large_ordinary
#print axioms TotalColoring.bound_of_host
#print axioms TotalColoring.bound_of_tight
#print axioms TotalColoring.Paint.large_mixed
#print axioms TotalColoring.Extraction.Extracted.contacts
#print axioms TotalColoring.Extraction.Contacts.closed_misses
#print axioms TotalColoring.Oriented.System.realized
#print axioms TotalColoring.Selection.MenuData.uniform_schedule
#print axioms TotalColoring.Host.realize_extracted
#print axioms TotalColoring.exists_prepared
#print axioms TotalColoring.bound_of_prepared
#print axioms TotalColoring.EvenHost.reduce_host
#print axioms TotalColoring.Paint.assign_tight_of_bounds
#print axioms TotalColoring.Selection.Source.efron_stein
#print axioms TotalColoring.Selection.Source.moments
#print axioms TotalColoring.Selection.VacancyData.score_moment
#print axioms TotalColoring.Oriented.System.polynomial_run
#print axioms TotalColoring.Piece.Layout.realize
#print axioms TotalColoring.Piece.TightPair.layout
#print axioms TotalColoring.Piece.First.layout
#print axioms TotalColoring.BeforeTight.finish
#print axioms TotalColoring.bound_of_exterior
#print axioms TotalColoring.Oriented.System.open_run
#print axioms TotalColoring.Selection.BitTable.force_event
#print axioms TotalColoring.Selection.ContactData.light
#print axioms TotalColoring.Selection.ContactData.calibrated_set
#print axioms TotalColoring.Selection.ContactData.small_tail
#print axioms TotalColoring.Selection.ContactData.calibrated
#print axioms TotalColoring.Oriented.System.contact_run
#print axioms TotalColoring.Selection.BitTable.total_moment
#print axioms TotalColoring.Selection.ContactData.forced_of_predictable
#print axioms TotalColoring.Selection.VacancyData.cost_estimate
#print axioms TotalColoring.Selection.VacancyData.matrix_cost
#print axioms TotalColoring.Oriented.System.real_charge_mass
#print axioms TotalColoring.Oriented.System.real_tails
#print axioms TotalColoring.Selection.VacancyData.exists_small_entry
#print axioms TotalColoring.Oriented.System.real_run
#print axioms TotalColoring.Oriented.System.Pack.switched
#print axioms TotalColoring.Oriented.System.Pack.misses
#print axioms TotalColoring.Oriented.System.Pack.discrepancy_total
#print axioms TotalColoring.Oriented.System.holders
#print axioms TotalColoring.Oriented.System.Separated.late_classes
#print axioms TotalColoring.LateChoice.Triples.split_all
#print axioms TotalColoring.LateChoice.Division.finish
#print axioms TotalColoring.LateChoice.two_slots
#print axioms TotalColoring.Oriented.System.Separated.complete_exterior
#print axioms TotalColoring.Divide.divide
#print axioms TotalColoring.Divide.Scheme.reduce
#print axioms TotalColoring.Divide.Scheme.finish
#print axioms TotalColoring.Kempe.exists_balanced
#print axioms TotalColoring.Kempe.Pairs.two
#print axioms TotalColoring.Kempe.divisions
#print axioms TotalColoring.Kempe.late
#print axioms TotalColoring.Kempe.Balanced.discrepancy_sum
#print axioms TotalColoring.Extraction.contact_half
#print axioms TotalColoring.Oriented.System.Separated.finish_late
#print axioms TotalColoring.Oriented.System.Separated.physical
#print axioms TotalColoring.Oriented.System.Classes.join_discrepancy_sum
#print axioms TotalColoring.Oriented.System.Classes.join_count_bound
#print axioms TotalColoring.Oriented.System.AfterSwitch.fresh
#print axioms TotalColoring.Oriented.System.Classes.render
#print axioms TotalColoring.Oriented.System.AfterSwitch.render
#print axioms TotalColoring.EvenHost.sampling_threshold
#print axioms TotalColoring.EvenHost.Sampling.first_matching
#print axioms TotalColoring.EvenHost.odd_hosts
#print axioms TotalColoring.Split.orient
#print axioms TotalColoring.Split.balanced_choice
#print axioms TotalColoring.Split.trim
#print axioms TotalColoring.Split.division
#print axioms TotalColoring.Split.Divides.many
#print axioms TotalColoring.Edmonds.Feasible.perfect
#print axioms TotalColoring.Edmonds.Feasible.decompose
#print axioms TotalColoring.Edmonds.uniform
#print axioms TotalColoring.Split.even_uniform
#print axioms TotalColoring.Round.dyadic
#print axioms TotalColoring.Round.start
#print axioms TotalColoring.Round.gram_bound
#print axioms TotalColoring.Round.mean_gram
#print axioms TotalColoring.Round.gram_change
#print axioms TotalColoring.Round.simultaneous
#print axioms TotalColoring.Round.signs
#print axioms TotalColoring.Round.cut
#print axioms TotalColoring.Round.halving
#print axioms TotalColoring.Round.Good.shorten
#print axioms TotalColoring.Round.Ready.round
#print axioms TotalColoring.Round.pick
#print axioms TotalColoring.Round.stage
#print axioms TotalColoring.Round.Picked.remaining
#print axioms TotalColoring.Round.Picked.full
#print axioms TotalColoring.Restore.prune
#print axioms TotalColoring.Restore.copies
#print axioms TotalColoring.Restore.simultaneous
#print axioms TotalColoring.Restore.fill
#print axioms TotalColoring.Restore.cross_limit
#print axioms TotalColoring.Restore.density
#print axioms TotalColoring.Restore.restore
#print axioms TotalColoring.Restore.Layout.copies
#print axioms TotalColoring.Restore.restrict_requests_le
#print axioms TotalColoring.Stages.iterate
#print axioms TotalColoring.Stages.early
#print axioms TotalColoring.Reserve.factors
#print axioms TotalColoring.Reserve.doubled
#print axioms TotalColoring.Reserve.jump
#print axioms TotalColoring.Stages.supply
#print axioms TotalColoring.Stages.imbalance
#print axioms TotalColoring.Stages.bounds
#print axioms TotalColoring.Stages.on_host
#print axioms TotalColoring.Host.Parts.Classes.totals
#print axioms TotalColoring.Stages.prepared
#print axioms TotalColoring.Kempe.double_pair
#print axioms TotalColoring.Kempe.smooth
#print axioms TotalColoring.Kempe.Doubles.two
#print axioms TotalColoring.Kempe.turn_smooth
#print axioms TotalColoring.Spread.Tests.incidence
#print axioms TotalColoring.Spread.cut
#print axioms TotalColoring.Spread.pass
#print axioms TotalColoring.Spread.spread
#print axioms TotalColoring.Spread.simultaneous
#print axioms TotalColoring.Host.Parts.balance_early
#print axioms TotalColoring.Prepared.pair_sizes
#print axioms TotalColoring.Host.Parts.WalkInput.jump_law
#print axioms TotalColoring.Host.Parts.WalkInput.data
#print axioms TotalColoring.Host.Parts.round_cut
#print axioms TotalColoring.Host.Parts.jump_actual_cut
#print axioms TotalColoring.Prepared.mixed_cut
#print axioms TotalColoring.Host.Parts.WalkInput.live_rich
#print axioms TotalColoring.Host.Parts.WalkInput.targets_rich
#print axioms TotalColoring.Host.Parts.WalkInput.system
#print axioms TotalColoring.Host.Parts.WalkInput.return_diagonal
#print axioms TotalColoring.Host.Settings.select
#print axioms TotalColoring.Host.exists_timing
#print axioms TotalColoring.Host.Parts.WalkInput.link
#print axioms TotalColoring.StoppedWalk.Kernel.pair_spread
#print axioms TotalColoring.Host.Parts.WalkInput.flow_energy_sum
#print axioms TotalColoring.Flow.solve
#print axioms TotalColoring.Flow.distribute
#print axioms TotalColoring.StoppedWalk.JumpData.pair_valid
#print axioms TotalColoring.StoppedWalk.pair_insert_total
#print axioms TotalColoring.Host.Parts.WalkInput.distribution
#print axioms TotalColoring.Host.Parts.WalkInput.direct_total_small
#print axioms TotalColoring.Host.Parts.WalkInput.direct_insert
#print axioms TotalColoring.Host.Parts.WalkInput.table
#print axioms TotalColoring.Flow.budget
#print axioms TotalColoring.FlowChoice.select
#print axioms TotalColoring.Flow.simultaneous
#print axioms TotalColoring.Flow.Table.conflict_cost
#print axioms TotalColoring.Host.Parts.WalkInput.transfer_visit
#print axioms TotalColoring.Host.Parts.WalkInput.transfer_insert
#print axioms TotalColoring.Host.Parts.WalkInput.clean_tail
#print axioms TotalColoring.Flow.Table.core_counts
#print axioms TotalColoring.Flow.light_tests
#print axioms TotalColoring.Oriented.System.guard_tests
#print axioms TotalColoring.Oriented.System.joint_transfers
#print axioms TotalColoring.Oriented.System.protect_transfer
#print axioms TotalColoring.Host.Parts.WalkInput.rowSupport
#print axioms TotalColoring.Oriented.System.holders_waiting
#print axioms TotalColoring.Oriented.System.Link.previous
#print axioms TotalColoring.Host.Parts.WalkInput.launch
#print axioms TotalColoring.Host.Parts.WalkInput.change_signed
#print axioms TotalColoring.Host.Parts.WalkInput.realized_transfer
#print axioms TotalColoring.Host.Parts.WalkInput.avoid_chosen
#print axioms TotalColoring.Host.Parts.transfer_budget
#print axioms TotalColoring.Flow.holder_polynomial
#print axioms TotalColoring.Host.Parts.WalkInput.move
#print axioms TotalColoring.Host.Parts.WalkInput.switch_paths
#print axioms TotalColoring.Host.Parts.WalkInput.exterior_paint
#print axioms TotalColoring.Host.EarlyScale.supply
#print axioms TotalColoring.exterior_settings
#print axioms TotalColoring.Prepared.retight_first
#print axioms TotalColoring.Prepared.retight_pair
#print axioms TotalColoring.Prepared.relarge
#print axioms TotalColoring.Prepared.assemble
#print axioms TotalColoring.exterior_coloring
#print axioms TotalColoring.large_degree_bound
#print axioms TotalColoring.theorem_1_2
#print axioms TotalColoring.total_coloring

universe u

example :
    ∃ D : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D ≤ G.maxDegree →
      ∃ (vertex : G.Coloring (Fin (G.maxDegree + 2)))
        (edge : G.lineGraph.Coloring (Fin (G.maxDegree + 2))),
        ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → vertex v ≠ edge e :=
  TotalColoring.total_coloring.{u}

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`TotalColoring).isPrefixOf env.header.moduleNames[idx]! do continue
    if info.isAxiom then throwError "New project axiom {name}"
    if !info.isTheorem then continue
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do throwError "{name} uses {axiomName}"
    count := count + 1
  if count == 0 then throwError "No TotalColoring theorem was audited"
  logInfo m!"Audited {count} local theorem declarations and their transitive axioms."
