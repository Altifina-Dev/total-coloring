import MultiPick.ParityPaths
import MultiMoving.Parity

/-! The change in the sum of labels on free vertices is supported on
the selected terminals. For an ordinary core the labels can be taken
modulo two, and a color with no such terminal preserves its parity. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U Y : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m μ : ℕ} {u z γ T τ : ℝ} {X : System C S m T τ}
    {H : System.Transfers V C} {K : Trial V C m → Prop}

local notation "M" => packEdges G R ∅ u (extra A B (remain (actual G R u))) K
local notation "W" => switched G Y (packSites K) (M)

theorem PathEstimates.pack_delta {D : Type} [AddCommGroup D] {d : ℝ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (pack : X.Pack H K)
    (agree : ∀ c v, v ∉ H.used c → G.star (Y c) v = G.star (U c) v)
    (data : SwitchData G Y (packSites K) (M)) (zones : Zones A B S)
    (f : V → D) (cancel : ∀ i x y, Link A B i x y → f x + f y = 0)
    (k : I) (out : ∀ x, x ∉ A k ∪ B k → f x = 0) (c : C) :
    (∑ v, if ¬(G.star ((W) c) v).Nonempty then f v else 0) -
      (∑ v, if ¬(G.star (Y c) v).Nonempty then f v else 0) =
      ∑ q ∈ (testsAt m c (endsIn (A k ∪ B k))).filter K, f q.2.2.1 := by
  let a (v : V) := if ¬(G.star ((W) c) v).Nonempty then f v else 0
  let b (v : V) := if ¬(G.star (Y c) v).Nonempty then f v else 0
  let L := univ.filter (fun q => K q ∧ q.1 = c)
  rw [← sum_sub_distrib]
  calc
    _ = ∑ v ∈ packSites K c, (a v - b v) := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro v _ off
      simp only [a,b,data.outside off,sub_self]
    _ = ∑ v ∈ packSites K c, a v := by
      have old : ∑ v ∈ packSites K c, b v = 0 := spec.pack_old_total pack agree f cancel c
      rw [sum_sub_distrib, old, sub_zero]
    _ = ∑ q ∈ L, f q.2.2.1 := by
      rw [sites_sum pack]
      refine sum_congr rfl ?_
      intro q hq
      obtain ⟨kq,col⟩ := (mem_filter.mp hq).2
      have live : q.2.1 ∈ S := by
        have pos := (pack.allowed q kq).2
        unfold TotalColoring.Oriented.full at pos
        split at pos
        next kept => exact kept.1
        next => exact (lt_irrefl _ pos).elim
      have fresh := spec.pack_fresh_total pack f cancel q kq
      rw [col, out _ (zones.out _ live k), zero_add] at fresh
      refine Eq.trans (sum_congr rfl ?_) fresh
      intro v hv
      unfold a
      rw [data.inside (mem_packSites.mpr ⟨q,kq,col,hv⟩)]
    _ = _ := by
      symm
      refine sum_subset ?_ ?_
      · intro q hq
        obtain ⟨test,kq⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_univ _,kq,(mem_filter.mp test).2.1⟩
      intro q hq off
      obtain ⟨kq,col⟩ := (mem_filter.mp hq).2
      exact out _ fun hit =>
        off (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,col,hit⟩,kq⟩)

open private free_mod_two from MultiMoving.Parity

theorem PathEstimates.pack_parity {d : ℕ} {L : ℝ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u L μ)
    (pack : X.Pack H K)
    (agree : ∀ c v, v ∉ H.used c → G.star (Y c) v = G.star (U c) v)
    (data : SwitchData G Y (packSites K) (M))
    (k : I) (ord : B k = ∅) (c : C)
    (empty : ((testsAt m c (endsIn (A k ∪ B k))).filter K).card = 0) :
    ((A k).filter fun v => (G.star ((W) c) v).Nonempty).card % 2 =
      ((A k).filter fun v => (G.star (Y c) v).Nonempty).card % 2 := by
  have eq := spec.pack_delta pack agree data p.zones (mark (A k))
    (fun _ _ _ cross => cross.parity p.zones k ord) k
    (fun _ miss => ite_eq_right fun hit => miss (mem_union_left _ hit)) c
  rw [card_eq_zero.mp empty, sum_empty, sub_eq_zero, free_mod_two, free_mod_two,
    sub_right_inj] at eq
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

end
end MultiTotal.Shortcut
