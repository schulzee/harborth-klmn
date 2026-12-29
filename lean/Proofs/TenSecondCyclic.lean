import TenSecondDefs
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K}

def prodE (p q k l : ℕ) (W : Func K) : Func K :=
  fun u s v y => (u+v)*W u s v y*u^p*v^q*s^k*y^l

lemma prodE_mono (p q k l f e g h : ℕ) :
    prodE p q k l (mono f e g h : Func K) =
      mono (f+p+1) (e+k) (g+q) (h+l) + mono (f+p) (e+k) (g+q+1) (h+l) := by
  funext u s v y
  simp only [prodE,mono,Pi.add_apply,pow_add,pow_one]; ring

lemma prodE_eval (J : Arr K) (p q k l : ℕ) :
    prodE p q k l (eval J) = ∑ i, ∑ j, ∑ a, ∑ b, J i j a b •
      prodE p q k l (mono i.val a.val j.val b.val) := by
  funext u s v y
  simp only [prodE,mono,eval,OrderOne.Shift.val,Finset.sum_apply,mul_sum,sum_mul,
    Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma cyclicE (p q k l : ℕ) (hp : p ≤ 2)
    (cap : ∀ i j a b, J i j a b ≠ 0 → i.val ≤ 5 ∧ a.val+k ≤ 7) :
    E (D.along (root r t)) J p q k l = 0 := by
  change D.quad (lift D.matrix (root r t)) (prodE p q k l (eval J)) = 0
  rw [prodE_eval]
  simp only [map_sum,map_smul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases z : J i j a b = 0
  · simp [z]
  have h := cap i j a b z
  rw [prodE_mono,map_add,D.quad_mono,D.quad_mono,Data.prodTest,Data.prodTest,
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),zero_add,smul_zero]

lemma shiftE (div : Divided J B) (p q k l : ℕ) :
    E D J p q k l = E D B p q (k+1) l + E D B p q k (l+1) := by
  simp only [E,← map_add]
  congr 1
  funext u s v y
  simp only [div u s v y,Pi.add_apply,pow_succ]
  ring

end
end Harborth.EvenStage.Ten
