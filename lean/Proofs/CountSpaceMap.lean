import CountSpace
import TransitiveDetector

namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α]
open Harborth.Paper1
variable {n : ℕ} (y : Fin n → K) (X : Fin n → (α → K) →ₗ[K] (α → K))

def moments (q J : ℕ) : box K α q →ₗ[K] (Fin J → α → K) where
  toFun p t a := ∑ i, lagrangeWeight y i * y i ^ t.val * X i (ev (y i) p.val) a
  map_add' := by
    intro p q
    funext t a
    simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c p
    funext t a
    simp [mul_sum,mul_left_comm]

def nullity (q J : ℕ) : ℤ := finrank K (LinearMap.ker (moments y X q J))

theorem drop_bound (q : ℕ) {J H : ℕ} (le : J ≤ H) :
    nullity y X q J ≤ nullity y X q H + ((H:ℤ)-J)*Fintype.card α := by
  let f := moments y X q J
  let g := moments y X q H
  let rest : LinearMap.ker f →ₗ[K] (Fin (H-J) → α → K) :=
    { toFun := fun p i => g p.val ⟨J+i.val,by omega⟩
      map_add' := by intros; funext i; simp
      map_smul' := by intros; funext i; simp }
  have sub : (LinearMap.ker rest).map (LinearMap.ker f).subtype ≤ LinearMap.ker g := by
    rintro _ ⟨p,hp,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    by_cases hi : i.val < J
    · exact congrFun (LinearMap.mem_ker.mp p.property) ⟨i.val,hi⟩
    let j : Fin (H-J) := ⟨i.val-J,by omega⟩
    have eq := congrFun (LinearMap.mem_ker.mp hp) j
    change g p.val ⟨J+j.val,by omega⟩ = 0 at eq
    rw [show (⟨J+j.val,by omega⟩ : Fin H) = i by apply Fin.ext; dsimp [j]; omega] at eq
    exact eq
  have dim := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at dim
  have top := Submodule.finrank_le (LinearMap.range rest)
  rw [finrank_pi_fintype] at top
  simp only [finrank_pi,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at top
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥(LinearMap.ker f)) (V₂:=Fin (H-J) → α → K) rest
  unfold nullity
  dsimp [f,g] at dim eq
  zify at top
  rw [Int.natCast_sub le] at top
  omega

#print axioms drop_bound
end
end Harborth.EvenStage.Positive.Filtration

