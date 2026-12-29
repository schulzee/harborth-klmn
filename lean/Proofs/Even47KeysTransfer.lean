import Even47KeysCut
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000
variable {U : ℕ → Slot a d} {j : ℕ} {ha : 0 < a}

theorem rowTail_twice (hQ : Q ∈ spanOf (totalBox a d (i+1))) :
    rowTail a d (rowTail a d (wSlot a d * Q)) = rowTail a d Q := by
  induction hQ using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    unfold totalBox at hz
    rw [rowTail_w z (by omega)]
    split
    · rfl
    · rw [map_zero,rowTail_mono z (by omega)]
      funext k r b t
      rw [tail_low _ _ (by omega)];simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,map_add,map_add,hx,hy,map_add]
  | smul x y _ hy => rw [mul_smul_comm,map_smul,map_smul,hy,map_smul]

theorem rowTail_iter (hQ : Q ∈ spanOf (totalBox a d i)) :
    (rowTail a d)^[i+1] (wSlot a d ^ i * Q) = rowTail a d Q := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc,ih (multiply_box hQ),rowTail_twice hQ]

theorem rowTail_div (tw : Tower J U) (j : ℕ) :
    rowTail a d (U j) = zSlot a d * rowTail a d (U (j+1)) + remainder (rowTail a d (U j)) := by
  conv_lhs => rw [tw.div j]
  rw [map_add]
  funext k r b t
  simp only [rowTail,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.mul_apply,zSlot,remainder]
  apply congrArg (· + _)
  simp only [mul_sum]
  apply sum_congr rfl;intro n _
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl;intro x _;ring

theorem rowTail_free (tw : Tower J U) (j : ℕ) (r t : A a) (b : A d) :
    (∑ k, weight u k * rowTail a d (U j) k r b t) = 0 := by
  simp only [rowTail,LinearMap.coe_mk,AddHom.coe_mk,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero;intro n _
  rw [sum_comm]
  apply sum_eq_zero;intro x _
  rw [← mul_zero (recover s n x * tailAtom a (s r) (s t) n : K a d),
    ← short_free _ (tw.cap j) x t b,mul_sum]
  apply sum_congr rfl;intro k _;ring

def transferH (D : B1 a d) (V X : Slot a d) := HH D (wSlot a d * Yslot a d * V * X)

theorem transfer_step (D : B1 a d) (tw : Tower J U) (j m : ℕ) :
    transferH D (rowTail a d (U (j+1))) (U m) =
    transferH D (rowTail a d (U j)) (U (m+1)) := by
  unfold transferH HH
  apply congrArg;funext r b t
  conv_lhs => rw [tw.div m]
  conv_rhs => rw [rowTail_div tw j]
  simp only [Pi.mul_apply,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl; intro k _;ring
  · trans (0 : K a d)
    · rw [← mul_zero ((s r+s t)*s t*U m b r b t),← rowTail_free tw (j+1) r t b,mul_sum]
      apply sum_congr rfl;intro k _;unfold wSlot Yslot remainder;ring
    · symm
      rw [← mul_zero ((s r+s t)*s t*rowTail a d (U j) b r b t),← short_free _ (tw.cap (m+1)) r t b,mul_sum]
      apply sum_congr rfl;intro k _;unfold wSlot Yslot remainder;ring

theorem transfer (D : B1 a d) (tw : Tower J U) (j m : ℕ) :
    transferH D (rowTail a d (U j)) (U m) = transferH D (rowTail a d J) (U (j+m)) := by
  induction j generalizing m with
  | zero => rw [tw.start,zero_add]
  | succ j ih => rw [transfer_step D tw j m,ih,show j+(m+1)=j+1+m by omega]

#print axioms transfer
#print axioms rowTail_iter
end
end Harborth.Even47.Ordered
