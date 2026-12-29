import TenRowLiftPath
import SevenFirstMultiplier
import TenColumn
namespace Harborth.EvenStage.Ten.RowLift
open Harborth.Paper1 Harborth.Paper2 Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) {J : Arr K} (r : Row) (t : Col)
set_option maxHeartbeats 1200000
variable [CharP K 2]
lemma move (fit : Fits D J) (q k l : ℕ) (hq : q ≤ 3) (hk : k ≤ 3) (hl : l ≤ 5) :
    D.quad D.lift (pairTerm J 4 q k (l+1)) =
    D.quad D.lift (pairTerm J 4 q (k+1) l) := by
  let H (i j : ℕ) : Func K := fun u s v y =>
    eval J u s v y * u^i * v^j * s^k * y^l * (s+y)
  have eq : D.quad D.lift (H 4 q) = D.quad D.lift (H q 4) := by
    apply shift_symmetry (d:=4) (H:=fun i j => D.quad D.lift (H i j)) _ le_rfl (by omega)
    intro i hi j hj
    rw [← sub_eq_zero,CharTwo.sub_eq_add,← fit.keys 1 (by decide) i j k l (by omega)
      (by omega) (by omega) hl,← map_add]
    congr 1
    funext u s v y
    simp only [H,Pi.add_apply,pow_succ]; ring
  apply CharTwo.add_eq_zero.mp
  rw [← CharTwo.add_self_eq_zero (D.quad D.lift (H q 4))]
  conv_rhs => lhs; rw [← eq]
  rw [← map_add,← map_add]
  congr 1
  funext u s v y
  simp only [H,Pi.add_apply,pairTerm,pow_succ]; ring

variable (adj : Adjacency D.matrix) (F : Row → K → K → K)
def lhs : (K → K → K → K) →ₗ[K] K where
  toFun M := ∑ a, lagrangeWeight D.x a ^ 2 * probe
    (D.tournaments adj a) D.u (F a) (fun x y => x^4 * M (D.x a) y (D.x a))
  map_add' _ _ := by simp [probe,mul_add,sum_add_distrib]
  map_smul' _ _ := by
    simp only [probe,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

def rhs (J : Arr K) : (K → K → K → K) →ₗ[K] K where
  toFun M := HH D r t (fun s v y => colStrip J 5 s v y * M s v y)
  map_add' _ _ := by simp [HH,mul_add,sum_add_distrib]
  map_smul' _ _ := by
    simp only [HH,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

abbrev G (D : Data K 9 10) (r : Row) (t : Col) := D.along (root r t)
variable (ng : NoG J) (tr : Data.RowTrace (a:=4) (d:=5) (G D r t) adj (eval J))
    (fac : ∀ a x y, eval J x (D.x a) y (D.x a) = (x+y)*F a x y)

include tr fac in
lemma trace_eq (q k l : ℕ) (hq : q ≤ 3) (hk : k ≤ 2)
    (hl : l ≤ 4 ∨ (l ≤ 6 ∧ Fits (G D r t) J)) :
    Z (D.tournaments adj) D.x D.u F 4 q (k+l) =
    D.quad (lift D.matrix (root r t)) (pairTerm J 4 q k l) := by
  have eq (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) :
      Z (D.tournaments adj) D.x D.u F 4 q (i+j) =
      D.quad (lift D.matrix (root r t)) (pairTerm J 4 q i j) :=
    tr F (by intro a x y; rw [CharTwo.sub_eq_add]; exact fac a x y) 4 q i j (by decide) (by omega) hi hj
  by_cases small : l ≤ 4
  · exact eq _ _ (by omega) small
  obtain ⟨h,fit⟩ := hl.resolve_left small
  change _ = (G D r t).quad (G D r t).lift _
  rcases show l = 5 ∨ l = 6 by omega with z|z <;> subst l
  · rw [move _ fit q k 4 hq (by omega) (by decide),show k+5=k+1+4 by omega]
    exact eq _ _ (by omega) le_rfl
  · rw [move _ fit q k 5 hq (by omega) (by decide),move _ fit q (k+1) 4 hq
      (by omega) (by decide),show k+6=k+1+1+4 by omega]
    exact eq _ _ (by omega) le_rfl

include ng tr fac in
lemma basis (k q l : ℕ) (hk : k ≤ 2) (hq : q ≤ 3)
    (hl : l ≤ 4 ∨ (l ≤ 6 ∧ Fits (G D r t) J)) :
    lhs D adj F (fun s v y => s^k*v^q*y^l) = rhs D r t J (fun s v y => s^k*v^q*y^l) := by
  have h := trace_eq D r t adj F tr fac q k l hq hk hl
  rw [basis_path D r t ng q k l hq hk] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [lhs,probe,LinearMap.coe_mk,AddHom.coe_mk,Z,response,sum_mul,mul_sum,
      lagWt_eq_lagrangeWeight]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      by rw [pow_add]; ring
  · simp only [rhs,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]

end
end Harborth.EvenStage.Ten.RowLift
