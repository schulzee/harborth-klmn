import BundleAllMoment
namespace Harborth.EvenStage.BundleAll.Vertical
open Harborth.Paper1 Harborth.PoleCoefficients OrderOne.Shift Finset
open Harborth.EvenScalar (Grid Mask)
open Harborth.EvenScalar.Grid.Vertical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d m n L : ℕ}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))
    (A : Array4 K m n)

def mask : Mask K (2*d) (2*a+1) := fun i j b => D.matrix r i b j - D.matrix r c b j

def test (p q k l : ℕ) :=
  (D.along (root r c)).quad (D.along (root r c)).lift
    (fun u s v y => (u+v)*value A u s v y*u^p*v^q*s^k*y^l)

lemma test_key (cond : Conditions D r c L (value A)) (t p q k l : ℕ)
    (ht : t ≤ L) (hp : p+t < d) (hq : q < d+t) (hk : k+t ≤ a) (hl : l ≤ a+t) :
    test D r c A p q (k+1) l + test D r c A p q k (l+1) = 0 := by
  have e := cond.tiers D r c t ht p q k l hp hq hk hl
  unfold test
  rw [← map_add]
  refine Eq.trans ?_ e
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply']
  congr 1
  funext u s v y
  simp only [Pi.add_apply,Pi.mul_apply,mono,CharTwo.sub_eq_add,pow_succ]
  ring

set_option maxHeartbeats 1400000
variable (G : Grid K (2*d) (2*a+1)) (hs : G.s = D.u) (hu : G.u = D.x)
include hs hu
lemma bracket_eq (cap : EndCols a d L A) (p q k l : ℕ) (hp : p+2 ≤ d) :
    bracket G (mask D r c) (W D A k) p l q = test D r c A p q k l := by
  let B := fun b i z j => mask D r c i j z + D.matrix b c z j
  have sp (b i z j) : (D.along (root r c)).lift b i z j = B b i z j := by
    simp only [Data.along,Data.replaceLift,lift_root,B,mask];ring
  simp only [test,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,sp,B,show ∀ a b c d : K, a*(b+c)*d=a*b*d+a*c*d by intros; ring,sum_add_distrib]
  have hz (b z) : ∑ i, ∑ j, lagrangeWeight D.x b * lagrangeWeight D.x z *
      lagrangeWeight D.u i * lagrangeWeight D.u j * D.matrix b c z j *
        ((D.u i+D.u j)*value A (D.u i) (D.x b) (D.u j) (D.x z)*D.u i^p*D.u j^q*D.x b^k*D.x z^l) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_zero (lagrangeWeight D.x b * lagrangeWeight D.x z * lagrangeWeight D.u j *
      D.matrix b c z j * D.u j^q * D.x b^k * D.x z^l),
      ← column_zero D A cap hp (D.x b) (D.u j) (D.x z),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [Data.along,Data.replaceLift,hz,sum_const_zero,add_zero]
  simp only [bracket,Harborth.EvenScalar.Grid.H,Harborth.EvenScalar.Grid.wt,W,hs,hu,mul_sum,sum_mul]
  rw [Tri.interchange,sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma bracket_q (cap : EndCols a d L A) (p q k l : ℕ) (hp : p+2 ≤ d) :
    bracket G (mask D r c) (Q D A k) p l q =
      test D r c A p q (k+1) l + test D r c A p q k (l+1) := by
  rw [← bracket_eq D r c A G hs hu cap _ _ _ _ hp,← bracket_eq D r c A G hs hu cap _ _ _ _ hp]
  simp only [bracket,Harborth.EvenScalar.Grid.H,Q,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms bracket_q
end
end Harborth.EvenStage.BundleAll.Vertical
