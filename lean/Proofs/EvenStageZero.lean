import EvenStagePlain

/-! Card 202. Initial-stage identity of Lemma 5(a) from the original
crossings and keys alone, with the (B1) adjacency and cycle axioms. -/
namespace Harborth.EvenStage.Data
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d L m n : ℕ}

def common (D : Data K m n) (J : Coeff K a d L) : RowArray K m n :=
  fun p i j => D.matrix p i p j * eval J (D.u i) (D.x p) (D.u j) (D.x p)

theorem row_square [CharP K 2] (D : Data K m (2*d)) (adj : Adjacency D.matrix)
    {J : Coeff K a d L} (hc : D.Cross J) :
    D.quad D.matrix (halfProd J) = rawS D.x D.u (D.common J) := by
  simp only [quad,LinearMap.coe_mk,AddHom.coe_mk,halfProd,rawS]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · have h := ordered_half D.u D.hu (D.x p) J (fun i j => D.matrix p i p j)
      (fun i j ne => by simpa [ne,char2_sub_eq_add] using adj p i p j)
    refine Eq.trans ?_ ((congrArg (factor D.x p p * ·) h).trans ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      simp only [factor,lagWt_eq_lagrangeWeight]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [common,Finset.mul_sum,mul_pow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have sq : D.matrix p i p j ^ 2 = D.matrix p i p j := by
        unfold matrix; split <;> simp
      rw [sq]; ring
  · intro q _ ne
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases e : i = j
    · simp [e,char2_add_self]
    by_cases b : D.bit p i q j
    · simp [hc p i q j ne.symm e b]
    · simp [matrix,b]

theorem first_square [CharP K 2] (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff K a d L} (hJ : J ∈ (D.along (root r t)).space a d L 0) :
    rawS D.x D.u (D.common J) =
      initialSquare D.x D.u ((D.along (root r t)).edges J) := by
  rw [← D.row_square adj (J:=J) hJ.1,D.path_square r t ho adj hJ]

theorem stage_zero (D : Data (GenField (2*a+2*d) (ZMod 2)) (2*a) (2*d))
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (r : Fin (2*a)) (t : Fin (2*d)) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff (GenField (2*a+2*d) (ZMod 2)) a d L}
    (hJ : J ∈ (D.along (root r t)).space a d L 0)
    (p q k l : ℕ) (hp : p ≤ d) (hq : q < d) (hk : k ≤ a) (hl : l ≤ a) (sum : k+l < 2*a) :
    rawZ D.x D.u (D.common J) p q (k+l) =
      rawF D.x D.u ((D.along (root r t)).edges J) p q k l +
      rawF D.x D.u ((D.along (root r t)).edges J) q p k l := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  rw [hx,hu]
  apply generic_initial a d _ _ _ _ p q k l hp hq hk hl sum
  · rw [← hx,← hu]; exact D.first_square r t ho adj hJ
  · rw [← hx,← hu]; exact (D.along (root r t)).tier_zero hJ.2

#print axioms first_square
#print axioms stage_zero
end
end Harborth.EvenStage.Data

