import MultiAttach.Part

/-!
Choose all replacement locations at once. Disjointness gives each moved
vertex a unique part index. Its representative is then the one specified
by the local assignment for that part.
-/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} {C : I → Type} (G : Graph V E)
    (S : I → Finset V) (f : ∀ i, V → C i)
    (dis : Pairwise fun i j => Disjoint (S i) (S j))

include dis in
private theorem route_exists (v : V) :
    ∃ q : Option (Σ i, C i), ∀ i z, q = some ⟨i,z⟩ ↔ v ∈ S i ∧ f i v = z := by
  by_cases met : ∃ i, v ∈ S i
  · obtain ⟨j,hj⟩ := met
    refine ⟨some ⟨j,f j v⟩,?_⟩
    intro i z
    by_cases eq : j = i
    · subst j
      exact ⟨fun h => ⟨hj,sigma_mk_injective (Option.some.inj h)⟩,
        fun ⟨_,h⟩ => by rw [h]⟩
    · exact ⟨fun h => False.elim (eq (congrArg Sigma.fst (Option.some.inj h))),
        fun h => False.elim (disjoint_left.mp (dis eq) hj h.1)⟩
  · refine ⟨none,?_⟩
    intro i z
    exact ⟨(fun h => nomatch h),fun h => False.elim (met ⟨i,h.1⟩)⟩

def route (v : V) : Option (Σ i, C i) := (route_exists S f dis v).choose

theorem route_some (i : I) (z : C i) (v : V) :
    route S f dis v = some ⟨i,z⟩ ↔ v ∈ S i ∧ f i v = z :=
  (route_exists S f dis v).choose_spec i z

theorem route_none (v : V) : route S f dis v = none ↔ ∀ i, v ∉ S i := by
  constructor
  · intro hn i hi
    have h := (route_some S f dis i (f i v) v).mpr ⟨hi,rfl⟩
    rw [hn] at h
    contradiction
  · intro hn
    cases h : route S f dis v with
    | none => rfl
    | some q => exact False.elim (hn q.1 ((route_some S f dis q.1 q.2 v).mp h).1)

theorem route_separate
    (sep : ∀ i e, G.a e ∈ S i → G.b e ∈ S i → f i (G.a e) ≠ f i (G.b e)) :
    Separate G (route S f dis) := by
  rintro e ⟨i,z⟩ ha hb
  obtain ⟨ma,ea⟩ := (route_some S f dis i z _).mp ha
  obtain ⟨mb,eb⟩ := (route_some S f dis i z _).mp hb
  exact sep i e ma mb (ea.trans eb.symm)

variable [Fintype V]

theorem route_part [∀ i, Fintype (C i)] (i : I) :
    part (route S f dis) i = S i := by
  ext v
  simp [part_iff,route_some]

theorem route_fiber (i : I) (z : C i) :
    fiber (route S f dis) ⟨i,z⟩ = (S i).filter (fun x => f i x = z) := by
  ext v
  rw [mem_fiber,route_some,mem_filter]

theorem route_stays :
    stays (route S f dis) = univ.filter (fun v => ∀ i, v ∉ S i) := by
  ext v
  rw [mem_stays,route_none,mem_filter,and_iff_right (mem_univ _)]

theorem route_load [Fintype E] (i : I) (z : C i) :
    (∑ v ∈ fiber (route S f dis) ⟨i,z⟩, G.deg v) =
      ∑ v ∈ (S i).filter (fun x => f i x = z), G.deg v := by
  rw [route_fiber]

end
end MultiTotal.Attach
