import EvenTranslateRank
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

variable {ι : Type} [Fintype ι] {φ : K →+* Fr K} {A : ι → Array4 K m n}
  {w : ι → Fr K} {P : Array4 K[X] m n}
  (eqn : ∀ i j k l, inc (P i j k l) = combination φ A w i j k l)
include eqn
lemma combined_alt (ha : ∀ t, Alt4 (A t)) : Alt4 P := by
  constructor
  · intro i j k l
    apply inc_inj
    rw [eqn,eqn]
    exact Finset.sum_congr rfl fun t _ => by rw [(ha t).1]
  · intro i k
    apply inc_inj
    rw [eqn,map_zero]
    exact Finset.sum_eq_zero fun t _ => by rw [(ha t).2,map_zero,mul_zero]

lemma combined_mask (M : I m → I m → I n → I n → Prop)
    (hm : ∀ t i j k l, A t i j k l ≠ 0 → M i j k l)
    {N : ℕ} (bd : ∀ i j k l, (action P i j k l).natDegree ≤ N)
    {i j : I m} {k l : I n} (nz : extract (action P) N i j k l ≠ 0) :
    SliceHit K i.val (fun f => ∃ p q : I m, p.val = f ∧ j.val ≤ q.val ∧ M p q k l) := by
  obtain ⟨m',n',c,d,src,deg,t⟩ := hit bd nz
  refine ⟨m',n',c,d,?_,deg,t⟩
  intro f hf
  obtain ⟨p,q,e,h,nz⟩ := src f hf
  have ne := (map_ne_zero_iff _ inc_inj).mpr nz
  rw [eqn] at ne
  obtain ⟨r,_,u⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact ⟨p,q,e,h,hm r p q k l ((map_ne_zero_iff _ φ.injective).mp (right_ne_zero_of_mul u))⟩

lemma combined_val (x y z r : K) (hx : φ x = base x + inc X)
    (hy : φ y = base y + inc X) (hz : φ z = base z) (hr : φ r = base r) :
    inc (Lifted (action P) x y z r) = ∑ t, w t * φ (val (A t) x y z r) := by
  unfold Lifted
  rw [action_eval]
  simp only [val,map_sum,map_mul,map_pow,map_add,Finset.mul_sum,hx,hy,hz,hr]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [eqn,combination,Finset.sum_mul,base,RingHom.coe_comp,Function.comp_apply,mul_assoc]
#print axioms combined_val

end
end Harborth.EvenStage.OrderOne.Shift
