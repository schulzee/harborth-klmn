import TenSquarePath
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
variable (n : ℕ) (hn : n ≤ 4)
    (g0 : ∀ q k l : ℕ, q ≤ 4 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => colStrip J 6 s v y * v^q * (s^k*y^l+s^l*y^k)) = 0)
    (d0 : n = 4 → ∀ q k l : ℕ, q ≤ 2 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => A.eval v * colStrip J 5 s v y * v^q * (s^k*y^l+s^l*y^k)) = 0)

abbrev TriFun (K : Type) := K → K → K → K

def localW (k b : ℕ) : TriFun K →ₗ[K] K where
  toFun M := ∑ i, lagWt D.u i ^ 2 * A.eval (D.u i) * Harborth.BasePaper.Spoke.Seven.probe
    (R D adj i) D.x (Tri.value (F i)) (fun s y => s^k * M (D.u i) (D.u i) y * y^b)
  map_add' _ _ := by simp [Harborth.BasePaper.Spoke.Seven.probe,mul_add,add_mul,sum_add_distrib]
  map_smul' _ _ := by
    simp only [Harborth.BasePaper.Spoke.Seven.probe,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def otherW (k b : ℕ) : TriFun K →ₗ[K] K where
  toFun M := VV D r (fun u v y => A.eval v * sample D J k u v y * (M u v y * y^b))
  map_add' _ _ := by simp [VV,mul_add,add_mul,sum_add_distrib]
  map_smul' _ _ := by
    simp only [VV,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include tr fac ha hn g0 d0
lemma lift_basis (p q k l b : ℕ) (hp : p ≤ n) (hq : q ≤ 2) (hk : k ≤ 4) (hl : l+b ≤ 2) :
    localW D adj F A k b (fun u v y => u^p * v^q * y^l) =
      otherW D J r A k b (fun u v y => u^p * v^q * y^l) := by
  refine Eq.trans ?_ ((wz_value D J r t adj tr F fac A ha n hn g0 d0 p q k (l+b) hp hq hk hl).trans ?_)
  · simp only [localW,Harborth.BasePaper.Spoke.Seven.probe,LinearMap.coe_mk,AddHom.coe_mk,wz,response,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by simp only [pow_add]; ring
  · simp only [otherW,LinearMap.coe_mk,AddHom.coe_mk,pow_add,mul_assoc]

lemma lift_strip (cap : ∀ f g e h, J f g e h ≠ 0 → e.val+h.val ≤ 6 ∧ e.val+g.val ≤ 6 ∧
      (4 ≤ e.val → f.val ≤ n))
    (k b e : ℕ) (hk : k ≤ 4) (he : 4+b ≤ e) :
    localW D adj F A k b (rowStrip J e) = otherW D J r A k b (rowStrip J e) := by
  have E : rowStrip J e = ∑ f, ∑ g, ∑ a, ∑ h,
      if a.val = e then J f g a h • (fun u v y : K => u^f.val * v^g.val * y^h.val)
      else 0 := by
    funext u v y
    simp only [rowStrip,Finset.sum_apply]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split
    · simp [mul_assoc]
    · rfl
  rw [E]
  simp only [map_sum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun h _ => ?_
  split
  · by_cases z : J f g a h = 0
    · simp [z]
    have ce := cap f g a h z
    rw [map_smul,map_smul,lift_basis D J r t adj tr F fac A ha n hn g0 d0
      f.val g.val k h.val b (by omega) (by omega) hk (by omega)]
  · simp

end
end Harborth.EvenStage.Ten.Square

