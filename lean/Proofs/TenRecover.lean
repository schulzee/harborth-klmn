import TenRecoverFactor
import TenBoost

/-! §12.2. The quadratic source coefficient cancels against the
auxiliary polynomial before the two derivative tests. -/
namespace Harborth.EvenStage.Ten
open Harborth.BasePaper.Spoke Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
set_option maxHeartbeats 1800000

variable [CharP K 2]

lemma Recovery.small [Infinite K] (fit : Fits D J) (fin : Final J)
    (z : ∀ s v, colStrip J 5 s v s = 0)
    (P : Fin 3 → Fin 3 → K) (eq : P 2 = cubic J) :
    ∃ A : Fin 2 → Fin 4 → K, ∀ s v,
      qVal (coeff J) s v + value P s v = ∑ i, ∑ j, A i j * s^i.val * v^j.val := by
  let A : Fin 2 → Fin 4 → K := fun i j =>
    coeff J i.castSucc j + if h : j.val < 3 then P i.castSucc ⟨j.val,h⟩ else 0
  refine ⟨A,?_⟩
  intro s v
  have h := (lead_eq fit fin z v).trans (leading fin P eq v)
  have top : (∑ j, coeff J 2 j * s^2 * v^j.val) = ∑ j, P 2 j * s^2 * v^j.val := by
    have e := coeff_row fit s v 2
    change (∑ j, coeff J 2 j * s^2 * v^j.val) = V J 2 1 v * s^2 at e
    rw [e,h]
    simp [Fin.sum_univ_succ]
    ring
  unfold qVal value
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (f:=fun i : Fin 3 => ∑ j, P i j * s^i.val * v^j.val),
    add_add_add_comm]
  have zero : (∑ j, coeff J (Fin.last 2) j * s^(Fin.last 2).val * v^j.val) +
      (∑ j, P (Fin.last 2) j * s^(Fin.last 2).val * v^j.val) = 0 := by
    change (∑ j, coeff J 2 j * s^2 * v^j.val) + (∑ j, P 2 j * s^2 * v^j.val) = 0
    rw [top,CharTwo.add_self_eq_zero]
  rw [zero,add_zero,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [A,Fin.sum_univ_succ]
  ring

omit [CharP K 2] in
lemma Recovery.sumHH (D : Data K 9 10) (r : Row) (t : Col) (P Q : K → K → K) (k q l : ℕ) :
    HH D r t (fun s v y => (s+y)*(Q s v+P s v)*s^k*v^q*y^l) =
      HH D r t (fun s v y => (s+y)*Q s v*s^k*v^q*y^l) +
      HH D r t (fun s v y => (s+y)*P s v*s^k*v^q*y^l) := by
  simp only [HH,mul_add,add_mul,sum_add_distrib]

theorem recover [Infinite K] (D : Data K 9 10) (r : Row) (t : Col)
    (ind : D.JointIndependent) (fit : Fits (D.along (root r t)) J)
    (fin : Final J) (case2 : CaseII D r t J) (z : ∀ s v, colStrip J 5 s v s = 0)
    (mom : ∀ q k l : ℕ, q ≤ 3 → k ≤ 2 → l ≤ 4 →
      HH D r t (fun s v y => colStrip J 5 s v y * s^k * v^q * y^l) = 0) :
    Recovered D r t J ∧ ∃ Q : Fin 3 → Fin 4 → K, ∀ s v y,
      colStrip J 5 s v y = (s+y)*qVal Q s v := by
  obtain ⟨P,hP,aux⟩ := case2.2
  have fac := Recovery.factor fit fin z
  refine ⟨?_,Recovery.coeff J,fac⟩
  simp only [fac] at mom
  have boost := two_boost D ind r t _ (Recovery.small fit fin z P hP) (by
    intro k q l hk hq hl
    rw [Recovery.sumHH,mom q k l hq (by omega) hl,aux k q l hk (by omega) (by omega),zero_add])
  intro q k l hq hk hl
  have eq := boost k q l (by omega) hq hl
  rw [Recovery.sumHH,aux k q l hk (by omega) (by omega),add_zero] at eq
  simpa only [fac] using eq

#print axioms recover
end
end Harborth.EvenStage.Ten

