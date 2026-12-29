import TenRowLift
import NineWeight
import TenRecover
namespace Harborth.EvenStage.Ten.RowLift
open Harborth.Paper1 Harborth.Paper2 Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] [CharP K 2] (D : Data K 9 10) {J : Arr K} (r : Row) (t : Col)
    (adj : Adjacency D.matrix) (F : Row → K → K → K)
    (ng : NoG J) (tr : Data.RowTrace (a:=4) (d:=5) (G D r t) adj (eval J))
    (fac : ∀ a x y, eval J x (D.x a) y (D.x a) = (x+y)*F a x y)
set_option maxHeartbeats 1200000

include ng tr fac in
lemma first (fit : Fits (G D r t) J) (T : Finset Row) (ht : T.card ≤ 5)
    (M : K → K → K → K) (C : Fin 3 → Fin 4 → Fin 2 → K)
    (eq : ∀ s v y, M s v y = ∑ k, ∑ q, ∑ l, C k q l * s^k.val * v^q.val * y^l.val) :
    lhs D adj F (fun s v y => (Nine.weightPoly D.x T).eval y * M s v y) =
    rhs D r t J (fun s v y => (Nine.weightPoly D.x T).eval y * M s v y) := by
  let A := Nine.weightPoly D.x T
  have ha : A.natDegree ≤ 5 := Nine.weightPoly_degree D.x T ht
  have ex (v : K) : A.eval v = ∑ q : Fin 6, A.coeff q.val * v^q.val := by
    have h := A.as_sum_range_C_mul_X_pow' (n:=6) (by omega)
    rw [Fin.sum_univ_eq_sum_range (fun q => A.coeff q * v^q)]
    simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X] using congrArg (Polynomial.eval v) h
  have repr : (fun s v y => (Nine.weightPoly D.x T).eval y * M s v y) =
      ∑ b : Fin 6, ∑ k, ∑ q, ∑ l, (A.coeff b.val * C k q l) •
        (fun s v y : K => s^k.val*v^q.val*y^(l.val+b.val)) := by
    funext s v y
    change A.eval y * M s v y = _
    rw [ex,eq,sum_mul]
    simp only [mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [repr]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun l _ => ?_
  rw [basis D r t adj F ng tr fac k.val q.val (l.val+b.val) (by omega) (by omega)
    (.inr ⟨by omega,fit⟩)]

include ng tr fac in
lemma second (Q : Fin 3 → Fin 4 → K) :
    lhs D adj F (fun s v y => y * qVal Q s v) =
    rhs D r t J (fun s v y => y * qVal Q s v) := by
  have repr : (fun s v y => y * qVal Q s v) =
      ∑ k, ∑ q, Q k q • (fun s v y : K => s^k.val*v^q.val*y^1) := by
    funext s v y
    simp only [qVal,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [repr]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
  rw [basis D r t adj F ng tr fac k.val q.val 1 (by omega) (by omega) (.inl (by decide))]

end
end Harborth.EvenStage.Ten.RowLift
