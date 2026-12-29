import EightSquareMultiplier
import EightWeightPrimary
namespace Harborth.EvenStage.Eight.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 900000

variable (D : Data K (2*m+1) 8) (J : Arr K m)
variable (r : Fin (2*m+1)) (t : Fin 8)
    (hlift : D.lift = lift D.matrix (root r t))
variable [CharP K 2]
variable (fit : Fits D J) (adj : Adjacency D.matrix)
  (tr : D.ColumnTrace (n:=4) adj (eval J))
  (F : Fin 8 → Tri K (2*m+1))
  (fac : ∀ i x y, eval J (D.u i) x (D.u i) y = (x+y) * Tri.value (F i) x y)
include fit tr fac
def lhs : (K → K → K → K) →ₗ[K] K where
  toFun M := ∑ i, lagWt D.u i ^ 2 * Harborth.BasePaper.Spoke.Seven.probe
    (columnTour (d:=4) D adj i) D.x (Tri.value (F i))
    (fun x y => x^m * M (D.u i) (D.u i) y)
  map_add' _ _ := by simp [Harborth.BasePaper.Spoke.Seven.probe,mul_add,sum_add_distrib]
  map_smul' _ _ := by
    simp only [Harborth.BasePaper.Spoke.Seven.probe,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

def rhs : (K → K → K → K) →ₗ[K] K :=
  (VV D r).comp (LinearMap.mul K (K → K → K → K) (fun u v y =>
    strip J m u v y + wMoment D.x (2*m+1) * (u^2 * value (primary J) u y)))

variable (hm : 4 ≤ m)
include hm hlift
lemma basis (p q l : ℕ) (hp : p ≤ 1) (hq : q ≤ 5) (hl : l < m-2) :
    lhs D adj F (fun u v y => u^p * v^q * y^l) =
    rhs D J r (fun u v y => u^p * v^q * y^l) := by
  have h := high D J fit adj tr F fac p q l hp hq (by omega)
  rw [path_high D J r t hlift hm fit p q l hp hl] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [lhs,Harborth.BasePaper.Spoke.Seven.probe,LinearMap.coe_mk,AddHom.coe_mk,Z,response,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      by rw [pow_add]; ring
  · simp only [rhs,LinearMap.comp_apply,LinearMap.mul_apply']
    congr 1
    funext u v y
    simp only [Pi.mul_apply,mul_assoc]

lemma lift_weight (T : Finset (Fin 8)) (ht : T.card ≤ 5) (ga : GaugeAt D r T (primary J)) :
    lhs D adj F (fun u v y => (weightPoly D.u T).eval v * value (primary J) u y) = 0 := by
  let A := weightPoly D.u T
  have ha : A.natDegree ≤ 5 := weightPoly_degree D.u T ht
  let W := fun u v y => A.eval v * value (primary J) u y
  have hz : rhs D J r W = 0 := by
    refine Eq.trans ?_ (gauge_weight (by omega) ga A ha (weightPoly_zero D.u T)
      _ (fit.strip_box hm) (wMoment D.x (2*m+1)))
    simp only [rhs,LinearMap.comp_apply,LinearMap.mul_apply']
    congr 1
    funext u v y
    exact mul_comm _ _
  have ex (v : K) : A.eval v = ∑ q : Fin 6, A.coeff q.val * v^q.val := by
    have h := A.as_sum_range_C_mul_X_pow' (n:=6) (by omega)
    rw [Fin.sum_univ_eq_sum_range (fun q => A.coeff q * v^q)]
    simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X] using congrArg (Polynomial.eval v) h
  have eq : W = ∑ q : Fin 6, ∑ p : Fin 2, ∑ l : Fin (m-2),
      (A.coeff q.val * primary J p l) • (fun u v y : K => u^p.val * v^q.val * y^l.val) := by
    funext u v y
    simp only [W,ex,value,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
    rw [sum_comm_cycle]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  change lhs D adj F W = 0
  rw [← hz,eq]
  simp only [map_sum,map_smul]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun l _ =>
    congrArg (fun z : K => (A.coeff q.val * primary J p l) • z)
      (basis D J r t hlift fit adj tr F fac hm _ _ _ (by omega) (by omega) l.isLt)

end
end Harborth.EvenStage.Eight.Square

