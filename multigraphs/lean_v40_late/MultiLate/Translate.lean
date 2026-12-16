import MultiCut.Origin
import MultiLate.Live

/-!
Project each active edge set to the edge names of the original graph.
The projection preserves incidences after restricting to physical
names. At exterior vertices no restriction is necessary.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "D₀" => narrow (H) (X) (univ.filter fun e => Sum.isLeft e)
local notation "f" => original G P N d

def translate (D : Finset (H₀).EdgeType) : Finset E :=
  (G.keptEdges P).filter fun e => ∃ h : e ∈ G.keptEdges P, activeName G P Q ⟨e,h⟩ ∈ D

theorem mem_translate {D : Finset (H₀).EdgeType} {e : E} :
    e ∈ translate G P Q D ↔ ∃ h : e ∈ G.keptEdges P, activeName G P Q ⟨e,h⟩ ∈ D := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨h,a⟩
  exact mem_filter.mpr ⟨h,h,a⟩

theorem translate_sub (D : Finset (H₀).EdgeType) : translate G P Q D ⊆ G.keptEdges P :=
  filter_subset _ _

theorem translate_at (D : Finset (H₀).EdgeType) (e : G.keptEdges P) :
    e.val ∈ translate G P Q D ↔ activeName G P Q e ∈ D := by
  rw [mem_translate]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨e.property,h⟩⟩

theorem translate_univ : translate G P Q univ = G.keptEdges P := by
  ext e
  simp [mem_translate]

theorem translate_lift {F : Finset E} (keep : F ⊆ G.keptEdges P) :
    translate G P Q (narrow (H) (X) (G.liftNames P Q F)) = F := by
  ext e
  rw [mem_translate]
  constructor
  · rintro ⟨h,he⟩
    exact (G.keptName_mem P Q ⟨e,h⟩).mp ((mem_narrow _ _).mp he)
  · intro he
    exact ⟨keep he,(mem_narrow _ _).mpr ((G.keptName_mem P Q ⟨e,keep he⟩).mpr he)⟩

theorem translate_mono {D L : Finset (H₀).EdgeType} (sub : D ⊆ L) :
    translate G P Q D ⊆ translate G P Q L := by
  intro e he
  obtain ⟨h,a⟩ := (mem_translate G P Q).mp he
  exact (mem_translate G P Q).mpr ⟨h,sub a⟩

theorem translate_disjoint {D L : Finset (H₀).EdgeType} (sep : Disjoint D L) :
    Disjoint (translate G P Q D) (translate G P Q L) := by
  refine disjoint_left.mpr fun e he hl => ?_
  obtain ⟨_,ha⟩ := (mem_translate G P Q).mp he
  obtain ⟨_,hb⟩ := (mem_translate G P Q).mp hl
  exact disjoint_left.mp sep ha hb

theorem translate_pairwise {C : Type} {Y : C → Finset (H₀).EdgeType}
    (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) :
    Pairwise fun i j => Disjoint (translate G P Q (Y i)) (translate G P Q (Y j)) :=
  fun _ _ ne => translate_disjoint G P Q (sep ne)

theorem translate_uncolored [DecidableEq E] {C : Type} [Fintype C]
    (Y : C → Finset (H₀).EdgeType) :
    translate G P Q (uncolored Y) =
      G.keptEdges P \ univ.biUnion (fun c => translate G P Q (Y c)) := by
  ext e
  rw [mem_translate, mem_sdiff]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro used
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp used
    exact mem_uncolored.mp h c ((translate_at G P Q _ ⟨e,he⟩).mp hc)
  · rintro ⟨he,h⟩
    exact ⟨he,mem_uncolored.mpr fun c hc => h (mem_biUnion.mpr
      ⟨c,mem_univ _,(translate_at G P Q _ ⟨e,he⟩).mpr hc⟩)⟩

theorem activeName_inc (x : V) (e : G.keptEdges P) :
    (H₀).Inc ((f) x) (activeName G P Q e) ↔ G.Inc x e.val :=
  (induced_inc (H) (X) ((f) x) (activeName G P Q e)).trans (G.keptName_inc P Q x e)

theorem activeName_other (x : V) (e : G.keptEdges P) :
    (H₀).other ((f) x) (activeName G P Q e) = (f) (G.other x e.val) := by
  have a : (H₀).a (activeName G P Q e) = (f) (G.a e.val) := rfl
  have b : (H₀).b (activeName G P Q e) = (f) (G.b e.val) := rfl
  unfold Graph.other
  rw [a,b]
  by_cases h : G.a e.val = x <;> simp [h]

private theorem left_name {x : V} {e : (H).EdgeType} (inc : (H).Inc (.inl x) e)
    (left : e.isLeft) : ∃ t, G.keptName P Q t = e := by
  have real : G.hostReal P Q e := by
    by_contra no
    have mem : e ∈ ((H).star univ (.inl x)).filter (fun a => ¬ G.hostReal P Q a) :=
      mem_filter.mpr ⟨(H).mem_star.mpr ⟨mem_univ _,inc⟩,no⟩
    rw [G.hostReal_complement] at mem
    have right := (mem_filter.mp mem).2
    cases e with
    | inl a => cases right
    | inr b => cases left
  rcases e with (t | t) | t
  · exact ⟨t,rfl⟩
  · exact real.elim
  · exact real.elim

theorem translate_star_filter (D : Finset (H₀).EdgeType) (x : V)
    (p : E → Prop) (q : (H₀).EdgeType → Prop) [DecidablePred p] [DecidablePred q]
    (ok : ∀ e : G.keptEdges P, p e.val ↔ q (activeName G P Q e)) :
    ((G.star (translate G P Q D) x).filter p).card =
      (((H₀).star (D ∩ (D₀)) ((f) x)).filter q).card := by
  have kept {e} (he : e ∈ (G.star (translate G P Q D) x).filter p) : e ∈ G.keptEdges P :=
    translate_sub G P Q D (G.mem_star.mp (mem_filter.mp he).1).1
  refine card_bij (fun e he => activeName G P Q ⟨e,kept he⟩) ?_ ?_ ?_
  · intro e he
    obtain ⟨mem,hp⟩ := mem_filter.mp he
    obtain ⟨h,inc⟩ := G.mem_star.mp mem
    rw [mem_filter,Graph.mem_star,activeName_inc,mem_inter,mem_narrow]
    exact ⟨⟨⟨(translate_at G P Q D ⟨e,kept he⟩).mp h,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,inc⟩,(ok ⟨e,kept he⟩).mp hp⟩
  · intro e he a ha eq
    exact congrArg Subtype.val ((G.keptName P Q).injective (congrArg Subtype.val eq))
  · intro a ha
    obtain ⟨mem,hq⟩ := mem_filter.mp ha
    obtain ⟨h,inc⟩ := (H₀).mem_star.mp mem
    obtain ⟨inD,left⟩ := mem_inter.mp h
    obtain ⟨e,eq⟩ := left_name G P Q (x := x) (e := a.val) ((induced_inc (H) (X) ((f) x) a).mp inc)
      (mem_filter.mp ((mem_narrow _ _).mp left)).2
    have same : activeName G P Q e = a := Subtype.ext eq
    subst a
    exact ⟨e.val,mem_filter.mpr ⟨G.mem_star.mpr ⟨(translate_at G P Q D e).mpr inD,
      (activeName_inc G P Q x e).mp inc⟩,(ok e).mpr hq⟩,rfl⟩

theorem translate_star (D : Finset (H₀).EdgeType) (x : V) :
    (G.star (translate G P Q D) x).card = ((H₀).star (D ∩ (D₀)) ((f) x)).card := by
  simpa only [filter_true] using
    translate_star_filter G P Q D x (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)

theorem translate_matching {D : Finset (H₀).EdgeType} (hm : (H₀).Matching D) :
    G.Matching (translate G P Q D) := by
  intro x
  rw [translate_star]
  exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (hm _)

theorem translate_hits (D : Finset (H₀).EdgeType) (i : I) :
    hits G (P.part i) (translate G P Q D) =
      hits (H₀) ((P.part i).map (f)) (D ∩ (D₀)) := by
  rw [hits, hits, sum_map]
  exact sum_congr rfl fun x _ => translate_star G P Q D x

omit [Fintype V] [Fintype I] in
private theorem exterior_left {x : V} (hx : P.exterior x) {e : (H).EdgeType}
    (inc : (H).Inc (.inl x) e) : e.isLeft := by
  cases e with
  | inl t => rfl
  | inr t =>
    obtain ⟨i,a,b,ha,hb,_⟩ := simpleNames_adj (TotalColoring.Host.join (G.padEmbed P N d) Q) t
    have off (y) : G.padEmbed P N d i y ≠ .inl x := by
      intro eq
      exact hx i ((block_iff G P N d x i).mp ((block_pad G P _ _).mp
        (mem_map.mpr ⟨y,mem_univ _,eq⟩)))
    rcases inc with h | h
    · exact (off a (ha.trans h)).elim
    · exact (off b (hb.trans h)).elim

theorem exterior_mask (D : Finset (H₀).EdgeType) {x : V} (hx : P.exterior x) :
    (H₀).star (D ∩ (D₀)) ((f) x) = (H₀).star D ((f) x) := by
  ext e
  rw [Graph.mem_star, Graph.mem_star, mem_inter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_narrow _ _).mpr
    (mem_filter.mpr ⟨mem_univ _,exterior_left G P Q hx ((induced_inc (H) (X) ((f) x) e).mp h.2)⟩)⟩,h.2⟩⟩

theorem translate_exterior (D : Finset (H₀).EdgeType) {x : V} (hx : P.exterior x) :
    (G.star (translate G P Q D) x).card = ((H₀).star D ((f) x)).card := by
  rw [translate_star, exterior_mask G P Q D hx]

theorem translate_exterior_to (D : Finset (H₀).EdgeType) {x : V} (hx : P.exterior x)
    (W : Finset V) :
    ((G.star (translate G P Q D) x).filter (fun a => G.other x a ∈ W)).card =
      (((H₀).star D ((f) x)).filter (fun a => (H₀).other ((f) x) a ∈ W.map (f))).card := by
  rw [translate_star_filter G P Q D x (fun a => G.other x a ∈ W)
    (fun a => (H₀).other ((f) x) a ∈ W.map (f)) (by
    intro e
    rw [activeName_other,mem_map']),exterior_mask G P Q D hx]

theorem exterior_deg {x : V} (hx : P.exterior x) : (H₀).deg ((f) x) = G.deg x := by
  have eq := translate_exterior G P Q univ hx
  rw [translate_univ, G.kept_exterior P hx] at eq
  exact eq.symm

theorem translate_exterior_free {C : Type} [Fintype C]
    {Y : C → Finset (H₀).EdgeType} (thin : ∀ c, (H₀).Matching (Y c))
    (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) (x : V) (hx : P.exterior x)
    (reg : G.deg x = d) {color : Option C}
    (label : ∀ c, color = some c ↔ ¬((H₀).star (Y c) ((f) x)).Nonempty)
    (free : color = none) :
    (G.star (translate G P Q (uncolored Y)) x).card = d - Fintype.card C := by
  have zero : Round.missed (H₀) Y ((f) x) = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun c h => ?_)
    simp only [mem_filter, mem_univ, true_and] at h
    have miss := (label c).mpr (not_nonempty_iff_eq_empty.mpr h)
    rw [free] at miss
    contradiction
  have eq := uncolored_degree_sum (H₀) sep thin ((f) x)
  rw [exterior_deg G P Q hx, reg, zero, Nat.add_zero] at eq
  exact (translate_exterior G P Q (uncolored Y) hx).trans (Nat.eq_sub_of_add_eq eq)

theorem translate_protected {M : Finset E} {D : Finset (H₀).EdgeType}
    (keep : M ⊆ G.keptEdges P) (inc : narrow (H) (X) (G.liftNames P Q M) ⊆ D) :
    M ⊆ translate G P Q D :=
  (translate_lift G P Q keep).symm.subset.trans (translate_mono G P Q inc)

end
end MultiTotal.Stage
