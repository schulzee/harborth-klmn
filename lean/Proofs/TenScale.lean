import TenShape
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]
open Polynomial
set_option maxHeartbeats 1600000

open scoped nonZeroDivisors
variable {m n : ℕ} {φ : K →+* Fr K} {c : Fr K} {A : Array4 K m n}
    {B : Array4 K[X] m n}

def Scaled (φ : K →+* Fr K) (c : Fr K) (A : Array4 K m n) (B : Array4 K[X] m n) :=
  ∀ i j k l, inc (B i j k l) = c * φ (A i j k l)

lemma pair_clear (φ : K →+* Fr K) (A P : Array4 K m n) :
    ∃ B Q c, c ≠ 0 ∧ Scaled φ c A B ∧ Scaled φ c P Q := by
  classical
  let v := fun p : Bool × I m × I m × I n × I n =>
    φ ((if p.1 then A else P) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite K[X]⁰ v
  have nd : inc (d:K[X]) ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr (nonZeroDivisors.ne_zero d.property)
  have hh (b i j k l) : ∃ p : K[X], inc p = inc (d:K[X]) * v (b,i,j,k,l) := by
    obtain ⟨p,hp⟩ := hd (b,i,j,k,l)
    rw [Algebra.smul_def] at hp
    exact ⟨p,hp⟩
  choose T h using hh
  exact ⟨T true,T false,_,nd,h true,h false⟩

namespace Scaled
variable (eqn : Scaled φ c A B)
include eqn

lemma src {i j k l} (nz : B i j k l ≠ 0) : A i j k l ≠ 0 := by
  intro e
  apply nz
  apply inc_inj
  rw [eqn i j k l,e,map_zero,mul_zero,map_zero]

lemma ne (nc : c ≠ 0) (na : A ≠ 0) : B ≠ 0 := by
  intro z
  apply na
  funext i j k l
  have t := eqn i j k l
  rw [z] at t
  exact φ.injective (((mul_eq_zero.mp (t.symm.trans (map_zero _))).resolve_left nc).trans
    (map_zero _).symm)

lemma alt (ha : Alt4 A) : Alt4 B := by
  constructor
  · intro i j k l
    apply inc_inj
    rw [eqn i j k l,eqn j i l k,ha.1 i j k l]
  · intro i k
    apply inc_inj
    rw [eqn i i k k,ha.2,map_zero,mul_zero,map_zero]

lemma evaluation [CharP K 2] (x y z w : K) (hx : φ x = base x + inc X)
    (hy : φ y = base y + inc X) (hz : φ z = base z) (hw : φ w = base w) :
    inc (Lifted (action B) x y z w) = c * φ (val A x y z w) := by
  unfold Lifted
  rw [action_eval]
  simp only [val,map_sum,map_mul,map_pow,map_add,Finset.mul_sum,hx,hy,hz,hw]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [eqn i j k l]
  simp only [base,RingHom.coe_comp,Function.comp_apply,mul_assoc]

lemma origin {N : ℕ} (bd : ∀ i j k l, (action B i j k l).natDegree ≤ N)
    {i j k l} (nz : extract (action B) N i j k l ≠ 0) : Source A i j k l := by
  obtain ⟨m',n',c,d,src,deg,t⟩ := hit bd nz
  refine ⟨m',n',c,d,?_,deg,t⟩
  intro f hf
  obtain ⟨p,q,he,le,u⟩ := src f hf
  exact ⟨p,q,he,le,eqn.src u⟩
end Scaled

lemma lower {N : ℕ} {i j k l} (nz : extract (action B) N i j k l ≠ 0) :
    ∃ p q : I m, i.val ≤ p.val ∧ j.val ≤ q.val ∧ B p q k l ≠ 0 := by
  have nt : action B i j k l ≠ 0 := fun z => nz (by rw [extract,z,coeff_zero])
  obtain ⟨p,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero nt
  obtain ⟨q,_,g⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul e)
  refine ⟨p,q,?_,?_,left_ne_zero_of_mul g⟩
  · exact le_of_not_gt fun lt => e (by rw [bin_zero _ _ lt,mul_zero])
  · exact le_of_not_gt fun lt => g (by rw [bin_zero _ _ lt,mul_zero])

end
end Harborth.EvenStage.Ten

