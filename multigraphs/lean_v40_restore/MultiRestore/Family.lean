import MultiRestore.Data

/-! Regular-set tests, singleton tests at all vertices, and additional
edge-restricted requests are fixed together before the matching choices. -/

namespace MultiTotal.Restore

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V]
    (D : Finset E) (H : Finset (Finset V)) (K : Finset (Request V E))

def requests : Finset (Request V E) :=
  (univ.image fun x => recv D {x}) ∪ H.image (recv D) ∪ K

theorem requests_single (x : V) : recv D {x} ∈ requests D H K :=
  mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩))

theorem requests_recv {Y : Finset V} (hY : Y ∈ H) : recv D Y ∈ requests D H K :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hY))

theorem requests_extra {J : Request V E} (hJ : J ∈ K) : J ∈ requests D H K :=
  mem_union_right _ hJ

private theorem request_load [DecidableEq V] (x : V) :
    ((requests D H K).filter fun J => x ∈ J.Y).card ≤
      1 + (H.filter fun Y => x ∈ Y).card + (K.filter fun J => x ∈ J.Y).card := by
  have one : ((univ.image fun y => recv D {y}).filter fun J => x ∈ J.Y).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (card_singleton (recv D {x})).le
    intro J hj
    obtain ⟨hit,hx⟩ := mem_filter.mp hj
    obtain ⟨y,_,rfl⟩ := mem_image.mp hit
    have eq : x = y := mem_singleton.mp hx
    rw [eq]
    exact mem_singleton_self _
  have sub : ((H.image (recv D)).filter fun J => x ∈ J.Y) ⊆
      (H.filter fun Y => x ∈ Y).image (recv D) := by
    intro J hj
    obtain ⟨hit,hx⟩ := mem_filter.mp hj
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hit
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hY,hx⟩)
  rw [requests,filter_union,filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add one ((card_le_card sub).trans card_image_le))) _)

private theorem test_cost {n d p : ℕ} (big : 2 ≤ d) (cap : n ≤ 1 + d^p + d^p) :
    n * (d+1) ≤ d^(p+4) := by
  have pos : 0 < d^p := pow_pos (by omega) _
  have hi : 6 ≤ d^3 := (by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left big 3)
  have pay : 3*(d+1) ≤ d^4 := by
    rw [pow_succ]
    exact le_trans (by omega : 3*(d+1) ≤ 6*d) (Nat.mul_le_mul_right d hi)
  rw [pow_add]
  calc
    _ ≤ d^p * 3 * (d+1) := Nat.mul_le_mul_right _ (by omega)
    _ = d^p * (3 * (d+1)) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ pay

theorem family [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E)
    (D : Finset E) (R : Finset V) (H : Finset (Finset V)) (K : Finset (Request V E))
    {d N μ g p : ℕ} (big : 2 ≤ d) (deg : ∀ x, (G.star D x).card ≤ d)
    (reps : ∀ x, x ∉ R → ((G.star D x).card:ℝ) ≤ 0.005*g)
    (mult : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y ∩ D).card ≤ μ)
    (pp : 2 ≤ p) (sets : ∀ Y ∈ H, Y ⊆ R ∧ Y.card ≤ 2002*N*d)
    (wide : 2002*N ≤ d) (load : ∀ x, (H.filter fun Y => x ∈ Y).card ≤ d^p)
    (extra : ∀ J ∈ K, J.names ⊆ D ∧ J.Y.card ≤ d^p ∧ (J.volume G :ℝ) ≤ (d:ℝ)^2+d)
    (few : ∀ x, (K.filter fun J => x ∈ J.Y).card ≤ d^p) :
    Family G D R (requests D H K) d N μ g (p+4) := by
  have info : ∀ J ∈ requests D H K, J.names ⊆ D ∧ J.Y.card ≤ d^p ∧
      ((∃ Y ⊆ R, J = recv D Y ∧ Y.card ≤ 2002*N*d) ∨ (J.volume G:ℝ) ≤ (d:ℝ)^2+d) := by
    intro J hj
    rcases mem_union.mp hj with hit | hk
    · rcases mem_union.mp hit with single | normal
      · obtain ⟨x,_,rfl⟩ := mem_image.mp single
        refine ⟨Subset.rfl,?_,Or.inr ?_⟩
        · change ({x} : Finset V).card ≤ d^p
          rw [card_singleton]
          exact Nat.succ_le_of_lt (pow_pos (by omega : 0 < d) p)
        · simpa only [Request.volume,recv,sum_singleton] using
            (Nat.cast_le (α := ℝ) |>.mpr (deg x)).trans (le_add_of_nonneg_left (sq_nonneg (d:ℝ)))
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp normal
      obtain ⟨sub,cap⟩ := sets Y hY
      have room : d^2 ≤ d^p := pow_le_pow_right₀ (by omega : 1 ≤ d) pp
      rw [sq] at room
      exact ⟨Subset.rfl,cap.trans ((Nat.mul_le_mul_right d wide).trans room),
        Or.inl ⟨Y,sub,rfl,cap⟩⟩
    obtain ⟨sub,cap,vol⟩ := extra J hk
    exact ⟨sub,cap,Or.inr vol⟩
  refine ⟨deg,reps,mult,requests_single D H K,fun J hj => (info J hj).1,?_,?_,
    fun J hj => (info J hj).2.2⟩
  · intro J hj
    exact test_cost big ((info J hj).2.1.trans (by omega))
  · intro x
    exact test_cost big ((request_load D H K x).trans
      (Nat.add_le_add (Nat.add_le_add_left (load x) _) (few x)))

end
end MultiTotal.Restore
