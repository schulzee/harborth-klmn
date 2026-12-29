import BaseRank
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Harborth.BasePaper
open Matrix Module

abbrev Vec (K : Type) (d : ℕ) := Fin d → K
abbrev AltIndex (d : ℕ) := Σ j : Fin d, Fin j.val
abbrev Tensor (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

theorem altCard (d : ℕ) : Fintype.card (AltIndex d) = d.choose 2 := by
  rw [Fintype.card_sigma, Nat.choose_two_right, ← Finset.sum_range_id,
    ← Fin.sum_univ_eq_sum_range (fun x => x)]
  simp

variable {K : Type} [Field K] {d e : ℕ}
noncomputable section

def symmMap (K : Type) [Field K] (d : ℕ) :
    Tensor K d →ₗ[K] (AltIndex d → K) where
  toFun Z := fun ⟨j,i⟩ =>
    let a : Fin d := ⟨i.val, lt_trans i.isLt j.isLt⟩
    Z a j + Z j a
  map_add' := by intros; funext x; simp; ring
  map_smul' := by intros; funext x; simp; ring

theorem symmSurj : Function.Surjective (symmMap K d) := by
  intro v
  let M : Tensor K d := Matrix.of fun i j =>
    if h : i.val < j.val then v ⟨j,⟨i.val,h⟩⟩ else 0
  refine ⟨M, ?_⟩
  funext x
  obtain ⟨j,i⟩ := x
  simp only [symmMap,M,LinearMap.coe_mk,AddHom.coe_mk,of_apply,dif_pos i.isLt,dif_neg (not_lt.mpr i.isLt.le),add_zero]

def squares (K : Type) [Field K] (d : ℕ) : Vec K d →ₗ[K] Tensor K d where
  toFun := diagonal
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem squaresSymm (v : Vec K d) : symmMap K d (squares K d v) = 0 := by
  funext x
  obtain ⟨j,i⟩ := x
  let a : Fin d := ⟨i.val, lt_trans i.isLt j.isLt⟩
  have ne : a ≠ j := ne_of_lt (show a < j from i.isLt)
  change diagonal v a j + diagonal v j a = 0
  simp [ne,Ne.symm ne]

def weighted (X : Matrix (Fin e) (Fin d) K) (μ : Vec K e) : Tensor K d →ₗ[K] Vec K e where
  toFun Z := fun i => μ i * ∑ j, ∑ k, X i j * Z j k * X i k
  map_add' := by
    intros; funext i
    simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c M; funext i
    simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [mul_left_comm c, Finset.mul_sum _ _ c]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring

variable [CharP K 2]

/-- Frobenius of an injective rectangular matrix has a left inverse, even
when the field is not perfect. -/
theorem squareInj (X : Matrix (Fin e) (Fin d) K) (hx : Function.Injective X.mulVec) :
    Function.Injective (X.map (frobenius K 2)).mulVec := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' X)
    (LinearMap.ker_eq_bot.mpr hx)
  have inv : LinearMap.toMatrix' g * X = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',hg,Matrix.toLin'_one]
  have inv' := congrArg (fun M => Matrix.map M (frobenius K 2)) inv
  rw [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)] at inv'
  intro x y eq
  have h := congrArg ((LinearMap.toMatrix' g).map (frobenius K 2)).mulVec eq
  rw [mulVec_mulVec,mulVec_mulVec,inv',one_mulVec,one_mulVec] at h
  exact h

theorem weightedSquares (X : Matrix (Fin e) (Fin d) K) (μ : Vec K e) (v : Vec K d)
    (i : Fin e) : weighted X μ (squares K d v) i =
      μ i * ((X.map (frobenius K 2)) *ᵥ v) i := by
  simp only [weighted,squares,LinearMap.coe_mk,AddHom.coe_mk,mulVec,dotProduct,
    map_apply,frobenius_def]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [diagonal_apply_eq]; ring
  · intro k _ h; simp [Ne.symm h]
  · simp

theorem weightedInj (X : Matrix (Fin e) (Fin d) K) (μ : Vec K e)
    (hx : Function.Injective X.mulVec) (hw : ∀ i, μ i ≠ 0) :
    Function.Injective ((weighted X μ).comp (squares K d)) := by
  intro x y eq
  apply squareInj X hx
  funext i
  have h := congrFun eq i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,weightedSquares,weightedSquares] at h
  exact mul_left_cancel₀ (hw i) h

#print axioms weightedInj
#print axioms symmSurj
end
end Harborth.BasePaper
