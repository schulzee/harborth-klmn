import TwoEven47GridMove
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Polynomial
def last (P : Coeff a d j) (p : A a) (q : A d) :=
  ∑ i, C (s p ^ i.1.val * u q ^ i.2.1.val * s p ^ i.2.2.val) *
    P i * Polynomial.X ^ (i.2.2.val-a)

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem last_zero (hf : f ∈ specA D j) (hn : Normalized f P)
    (p : A a) (q : A d) : last P p q = 0 := by
  apply inc_inj
  rw [map_zero,← vanish hf.1 p q,last,Special.value,map_sum]
  apply sum_congr rfl;intro i _
  simp only [map_mul,map_pow,inc_emb,hn i,labA,Sum.elim_inl,mul_pow,eps]
  have e := pow_add (inc (Polynomial.X : Polynomial (K a d))) (min i.2.2.val a) (i.2.2.val-a)
  rw [show min i.2.2.val a+(i.2.2.val-a)=i.2.2.val by omega] at e
  rw [e];ring

theorem edge_diag (P : Coeff a d j) (m : ℕ) (q : A d) (p : A a) (t : A d) :
    (last P p q).coeff m =
      lead (atOrder P m) q p t p + edge P m q p t p := by
  simp only [last,finsetSum_coeff,lead,edge,Finset.sum_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul_X_pow']
  unfold edgePart
  split_ifs <;> try omega
  all_goals simp only [coeff_C_mul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mono,atOrder,
    zero_add,add_zero,pow_zero,pow_add]
  all_goals first
    | rw [show i.2.2.val-a=0 by omega,Nat.sub_zero];ring
    | rw [show s (d:=d) p ^ i.2.2.val = s p ^ (i.2.2.val-a) * s p ^ a by
        rw [← pow_add,Nat.sub_add_cancel (by omega)]]; ring

#print axioms edge_diag
#print axioms last_zero
end
end Harborth.TwoEven47.Positive
