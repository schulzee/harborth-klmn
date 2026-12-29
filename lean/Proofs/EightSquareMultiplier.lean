import EightSquareVanish
import SevenFirstMultiplier
namespace Harborth.EvenStage.Eight.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 900000

def projectQ (u : Fin (2*m+1) → K) : (K → K → K) →ₗ[K] (K → K → K) where
  toFun Q x y := x^m * ∑ i, lagrangeWeight u i * u i ^ (m-1) *
    ((u i + y)^2 * Q (u i) y)
  map_add' _ _ := by funext x y; simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by
    funext x y
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

variable [CharP K 2] {u : Fin (2*m+1) → K}
lemma projectQ_mono (hu : Function.Injective u) (p q : ℕ) (hp : p < m) :
    projectQ u (fun x y => x^p*y^q) =
      if p+1 = m then (fun x y => x^(p+1)*y^q) else 0 := by
  funext x y
  have e (i) : lagrangeWeight u i * u i ^ (m-1) * ((u i+y)^2 * (u i ^ p * y ^ q)) =
      lagrangeWeight u i * u i ^ (m-1+p+2) * y ^ q +
      lagrangeWeight u i * u i ^ (m-1+p) * (y^2 * y^q) := by
    rw [CharTwo.add_sq,pow_add,pow_add]; ring
  change x^m * (∑ i, lagrangeWeight u i * u i ^ (m-1) *
    ((u i+y)^2 * (u i ^ p * y ^ q))) = _
  simp_rw [e,sum_add_distrib,← sum_mul]
  rw [power_sum hu _ (by omega),power_sum hu _ (by omega),if_neg (show m-1+p+1 ≠ 2*m+1 by omega)]
  split_ifs <;> first | omega | simp [show m = p+1 by omega] | simp

lemma multiplier (hu : Function.Injective u) (T : Tournament (Fin (2*m+1)))
    (F : K → K → K) (Q : Tri K (2*m+1)) (hw : Tri.Width m Q)
    (hz : ∀ p q, p < m → q < m → response T u F p q = 0) :
    Harborth.BasePaper.Spoke.Seven.probe T u F (timesU (Tri.value Q)) = Harborth.BasePaper.Spoke.Seven.probe T u F (projectQ u (Tri.value Q)) := by
  have eq : Tri.value Q = ∑ i, ∑ j, Q i j • (fun x y : K => x^i.val * y^j.val) := by
    funext x y
    simp only [Tri.value,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [eq]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases z : Q i j = 0
  · simp [z]
  have ij := hw i j z
  rw [projectQ_mono hu i.val j.val (by omega)]
  have e : timesU (fun x y : K => x^i.val*y^j.val) = (fun x y => x^(i.val+1) * y^j.val) := by
    funext x y; change x * (x^i.val*y^j.val) = _; ring
  rw [e]
  split
  · rfl
  · rw [map_zero]
    exact congrArg (fun a : K => Q i j • a) (hz (i.val+1) j.val (by omega) (by omega))


end
end Harborth.EvenStage.Eight.Square

