import TwoEven47GridReduced
import TwoEven47GridMiddle
import TwoEven47GridCount

namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Special Module LinearMap
set_option maxHeartbeats 800000
abbrev Tails (D : B1 a d) := (c : Level a d) → ↥(limA D c.val) × ↥(limB D c.val)

theorem tails_dim (D : B1 a d) (ha : 0 < a) (hd : 0 < d) :
    ∑ j ∈ Icc 1 (min a d - 1), sigma D j ≤ finrank (K a d) (Tails D) := by
  unfold Tails
  rw [Module.finrank_pi_fintype,← sum_attach]
  apply sum_le_sum
  intro j _
  rw [finrank_prod]
  exact sized D ha hd j.val

theorem center_dim (ha : 0 < a) (hd : 0 < d) (t : LevelZero D (limA D 0)) :
    a*(a-1)*d*(d-1) + finrank (K a d) (spaceA D 0) ≤ finrank (K a d) (center D) := by
  have e : middleA D ≤ ASpace a d := inf_le_left
  have f : middleB D ≤ BSpace a d := inf_le_left
  rw [center,center_size e f,add_assoc]
  exact Nat.add_le_add_left ((sizeA D ha hd 0).trans t.bound) _

/-- The remaining data of §§5–11. The image modulo the central summands
must recover every positive level. -/
structure Lifts (D : B1 a d) where
  level : LevelZero D (limA D 0)
  lift : Tails D →ₗ[K a d] Slot a d
  recover : ∀ x, lift x ∈ center D → x = 0
  caps : range lift ≤ spanOf (support a d)
  tests : ∀ J ∈ center D ⊔ range lift, ∀ L ∈ center D ⊔ range lift, form D J L = 0
  unique : ∀ J ∈ center D ⊔ range lift, Vanish D J → (∀ i p, J i p i p = 0) → J = 0

theorem Lifts.dim (ha : 0 < a) (hd : 0 < d) (t : Lifts D) :
    a*(a-1)*d*(d-1) + finrank (K a d) (spaceA D 0) +
      ∑ j ∈ Icc 1 (min a d-1), sigma D j ≤ finrank (K a d) (center D ⊔ range t.lift : Space a d) := by
  have inj : Function.Injective t.lift := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact t.recover x (hx.symm ▸ (center D).zero_mem)
  have ds : Disjoint (center D) (range t.lift) := by
    apply Submodule.disjoint_def.mpr
    rintro _ h ⟨x,rfl⟩
    rw [t.recover x h,map_zero]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (center D) (range t.lift)
  rw [ds.eq_bot,finrank_bot,add_zero,finrank_range_of_inj inj] at e
  rw [e]
  exact Nat.add_le_add (center_dim ha hd t.level) (tails_dim D ha hd)

theorem of_lifts (f : ∀ {a d}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d, Nonempty (Lifts D)) :
    ExactGrid := by
  apply exact_grid
  intro a d ha hd D
  obtain ⟨t⟩ := f ha hd D
  exact ⟨⟨_,sup_le (center_support _) t.caps,t.dim (by omega) (by omega),t.tests,t.unique⟩⟩

#print axioms of_lifts
end
end Harborth.TwoEven47.Grid
