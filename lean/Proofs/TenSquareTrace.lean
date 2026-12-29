import SevenColumnDefs
import TenSquareLocal
import TenSplit
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

variable (D : Data K 9 10) (J : Arr K)
variable [CharP K 2] (r : Row) (t : Col) (adj : Adjacency D.matrix)
    (tr : (D.along (root r t)).ColumnTrace (m:=4) (n:=5) adj (eval J))
    (F : Col → Tri K 9)
    (fac : ∀ i s y, eval J (D.u i) s (D.u i) y = (s+y)*Tri.value (F i) s y)
variable (A : Polynomial K) (ha : A.natDegree ≤ 2)

def R (i : Col) := columnTour (a:=4) (d:=5) D adj i

def wz (p q k l : ℕ) := ∑ i, lagWt D.u i ^ 2 * A.eval (D.u i) *
  (D.u i ^ (p+q) * response (R D adj i) D.x (Tri.value (F i)) k l)

omit [CharP K 2] in
lemma poly_eq (v : K) (h : A.natDegree ≤ 2) :
    A.eval v = ∑ a : Fin 3, A.coeff a.val * v^a.val := by
  have e := A.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun q => A.coeff q * v^q)]
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X] using congrArg (Polynomial.eval v) e

include tr fac ha
lemma trace_poly (p q k l : ℕ) (hp : p ≤ 4) (hq : q ≤ 2) (hk : k ≤ 4) (hl : l ≤ 2) :
    wz D adj F A p q k l = D.quad (lift D.matrix (root r t)) (fun u s v y =>
      eval J u s v y * u^p * v^q * A.eval v * (s^k * y^l + s^l * y^k)) := by
  have e : (fun u s v y => eval J u s v y * u^p * v^q * A.eval v * (s^k*y^l+s^l*y^k)) =
      ∑ a : Fin 3, A.coeff a.val • (fun u s v y =>
        eval J u s v y * u^p * v^(q+a.val) * (s^k*y^l+s^l*y^k)) := by
    funext u s v y
    rw [poly_eq A v ha]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul,pow_add]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [wz,poly_eq A _ ha,mul_sum,sum_mul,map_sum,map_smul,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have h := tr (fun i => Tri.value (F i)) (by intro i x y; rw [CharTwo.sub_eq_add]; exact fac i x y)
    p (q+a.val) k l (by omega) (by omega) hk (by omega)
  refine Eq.trans ?_ (congrArg (A.coeff a.val * ·) h)
  rw [Z,mul_sum]
  exact sum_congr rfl fun i _ => by
    change _ = A.coeff a.val * (lagWt D.u i ^ 2 *
      response (R D adj i) D.x (Tri.value (F i)) k l * D.u i^(p+(q+a.val)))
    simp only [pow_add]; ring

end
end Harborth.EvenStage.Ten.Square

