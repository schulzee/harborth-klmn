import TwoEven47ExchangeField
namespace Harborth.TwoEven47.Exchange
open Even47 Even47.Ordered Even47.Path Finset Harborth.TwoEven47.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000
open Even47.Limits Harborth.EvenStage.OrderOne.Shift

theorem mat_flip (D : B1 a d) (h : Tests a d j) (i : Box a d j) :
    extK (Special.mat labB D j h i) = Special.mat labA (graph D) j (tx h) (bx i) := by
  simp only [Special.mat,Matrix.of_apply,map_sum,map_mul,map_pow,ext_wp,ext_wq,ext_weight,
    ext_emb,sx,uy,sf,label]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [← (side : T a d ≃ T d a).sum_comp]
  refine sum_congr rfl fun t _ => ?_
  have cycle : (graph D).R (.inl (q,p)) (.inr (side t)) = D.R (.inl (p,q)) (.inr t) := by
    cases t <;> rfl
  rw [cycle]
  simp only [tx,bx,Equiv.coe_fn_mk,finCongr_apply,Fin.val_cast]
  ring

theorem eq_flip (r : A d × Fin (a-j)) (i : Box a d j) :
    extK (eqB labB j r i) = eqA labA j r (bx i) := by
  simp only [eqB,eqA,Matrix.of_apply,bx,Equiv.coe_fn_mk,apply_ite extK,map_mul,map_pow,
    ext_emb,uy,label,map_zero,finCongr_apply,Fin.val_cast]
  rfl

theorem rhs_flip (h : Tests a d j) (r : Fin (d+j) × A a) :
    extK (rhsB' labB j h r) = rhsA' labA j (tx h) r := by
  simp only [rhsB',rhsA',Matrix.of_apply,tx,Equiv.coe_fn_mk,apply_ite extK,map_mul,map_pow,
    ext_emb,sx,label,map_zero,finCongr_apply,Fin.val_cast]
  rfl

#print axioms mat_flip
end
end Harborth.TwoEven47.Exchange
