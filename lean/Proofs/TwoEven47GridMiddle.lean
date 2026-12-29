import TwoEven47GridDual
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap
set_option maxHeartbeats 500000

/-- The two projections of the regular solutions. The low tests are (5.2)
in the central box, and the high tests are equation (5.7). -/
structure LevelZero (D : B1 a d) (V : Type) [AddCommGroup V] [Module (K a d) V] where
  X : V →ₗ[K a d] Slot a d
  Y : V →ₗ[K a d] GSpace a d
  sep : ∀ x, X x = 0 → Y x = 0 → x = 0
  box : ∀ x, X x ∈ ASpace a d
  low : ∀ x L, L ∈ coreSpace a d ⊔ ASpace a d → form D (X x) L = 0
  high : ∀ x L, L ∈ BSpace a d → form D (X x + (Y x).val) L = 0

variable {V : Type} [AddCommGroup V] [Module (K a d) V] (m : LevelZero D V)

theorem LevelZero.image (x : V) : m.X x ∈ middleA D := by
  refine ⟨m.box x,?_⟩
  have le : coreSpace a d ⊔ ASpace a d ⊔ middleB D ≤ ker (form D (m.X x)) := by
    refine sup_le ?_ ?_
    · intro l hl
      exact LinearMap.mem_ker.mpr (m.low x l hl)
    · intro l hl
      apply LinearMap.mem_ker.mpr
      have t := m.high x l hl.1
      rw [map_add,LinearMap.add_apply,B_test hl (hi_support _ _ (m.Y x).property),add_zero] at t
      exact t
  intro l hl
  exact LinearMap.mem_ker.mp (le hl)

theorem LevelZero.zero (x : V) (h : m.X x = 0) :
    m.Y x ∈ (range (dualTest D)).dualCoannihilator := by
  apply (Submodule.mem_dualCoannihilator _).mpr
  rintro _ ⟨l,rfl⟩
  have g := m.high x l l.property
  rw [h,zero_add] at g
  exact g

theorem LevelZero.bound [FiniteDimensional (K a d) V] (m : LevelZero D V) :
    finrank (K a d) V ≤ finrank (K a d) (middleA D) + finrank (K a d) (middleB D) := by
  rw [← m.X.finrank_range_add_finrank_ker]
  apply Nat.add_le_add
  · apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    exact m.image x
  · let f := m.Y.domRestrict (ker m.X)
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x h
      exact Subtype.ext (m.sep x (LinearMap.mem_ker.mp x.property) h)
    rw [← finrank_range_of_inj inj]
    refine le_trans (Submodule.finrank_mono ?_) (b_bound D)
    rintro _ ⟨x,rfl⟩
    exact m.zero x (LinearMap.mem_ker.mp x.property)

#print axioms LevelZero.bound
end
end Harborth.TwoEven47.Grid
