import NineQuot
import TenShape
namespace Harborth.EvenStage.Nine
open Finset Harborth.Paper1 Ten
noncomputable section
variable {K : Type} [Field K] {q : ℕ} (D : Data K 9 10) (r : Row) (t : Col)
    (δ : ℕ) (Q : Fin q → Fin 3 → K)
set_option maxHeartbeats 1800000

def slices (D : Data K 9 10) (r : Row) (t : Col) (a : Col) : Mask :=
  fun i j => hmask D r t i a j

def co (Q : Fin q → Fin 3 → K) := fun e i => Q i e

lemma co_value (s v : K) : value Q s v = ∑ i, Eight.atY (co Q) v i * s^i.val := by
  simp only [value,Eight.atY,co,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def accum (a : Fin 2) (n : ℕ) (j : Ix) :=
  ∑ l, lagrangeWeight D.u l * D.u l ^ n *
    raw D.x (slices D r t l) δ (Eight.atY (co Q) (D.u l)) a j

variable (aux : Aux D r t (fun s v => s^δ * value Q s v))
include aux
lemma accum_zero (a : Fin 2) (n : ℕ) (hn : n ≤ 6) (b : ℕ) (hb : b ≤ 6) :
    ∑ j, lagrangeWeight D.x j * D.x j ^ b * accum D r t δ Q a n j = 0 := by
  refine Eq.trans ?_ (aux a.val n b (by omega) hn hb)
  simp only [accum,raw,mul_sum,HH,co_value,pow_add]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  unfold slices
  cases hmask D r t i l j <;> simp
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma obs_mom (n : ℕ) (hn : n ≤ 6) (d : Out) :
    ∑ l, lagrangeWeight D.u l * D.u l ^ n *
      obs D.x (slices D r t l) ∅ δ q (Eight.atY (co Q) (D.u l)) d = 0 := by
  obtain ⟨P,hP,e⟩ := PoleCoefficients.interpolate_null D.hx (b:=1) (by decide)
    (accum D r t δ Q d.1 n) (fun b hb => accum_zero D r t δ Q aux d.1 n hn b hb)
  have z : project D.x ∅ (accum D r t δ Q d.1 n) = 0 := by
    apply (project_iff D.hx (by simp) _).mpr
    refine ⟨P.coeff 0,P.coeff 1,?_⟩
    intro i _
    rw [← e]
    have eq := P.as_sum_range_C_mul_X_pow' (show P.natDegree < 2 by omega)
    conv_lhs => rw [eq]
    rw [show 2 = (1:ℕ)+1 by rfl,sum_range_succ,sum_range_one]; simp; ring
  have eq : accum D r t δ Q d.1 n =
      ∑ l, (lagrangeWeight D.u l * D.u l^n) •
        raw D.x (slices D r t l) δ (Eight.atY (co Q) (D.u l)) d.1 := by
    funext i; simp only [accum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq,map_sum] at z
  simpa only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,obs_apply,Pi.zero_apply]
    using congrFun z d.2

theorem across :
    ∃ L : Fin 3 → Out → K, ∀ a, obs D.x (slices D r t a) ∅ δ q
      (Eight.atY (co Q) (D.u a)) = Eight.atY L (D.u a) := by
  choose U deg val using fun d => PoleCoefficients.interpolate_null D.hu
    (b:=2) (by decide) (fun a => obs D.x (slices D r t a) ∅ δ q (Eight.atY (co Q) (D.u a)) d)
    (fun l hl => obs_mom D r t δ Q aux l hl d)
  refine ⟨fun i d => (U d).coeff i.val,?_⟩
  intro a
  funext d
  rw [← val]
  have e := (U d).as_sum_range_C_mul_X_pow' (show (U d).natDegree < 3 by
    have := deg d; omega)
  conv_lhs => rw [e]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Eight.atY,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => by ring

#print axioms across
end
end Harborth.EvenStage.Nine
