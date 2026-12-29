import ThreeOdd47FirstOp
import ThreeOdd47MaskPair

namespace Harborth.ThreeOdd47.Slot.First
open Harborth.Even47 (weight F)
open Finset Harborth.EvenScalar
noncomputable section
variable {a b e g h i : ℕ}

structure Operator (a b e g h i : ℕ) where
  L : PairOp (x (a:=a) (h:=b)) e g
  U : PairOp (y (a:=a) (h:=b)) i h
  yd : ∀ q, L.D (y q) = 0
  ye : ∀ q, L.E (y q) = 0
  le : e ≤ a
  lg : g ≤ a
  lh : h ≤ b
  li : i ≤ b

variable (V : Operator a b e g h i)
def Operator.act := V.U.op.comp V.L.op

theorem Operator.atom (p q : O a) (r s : O b) (u : K a b) :
    V.act ((weight x p * weight x q * x p) * (weight y r * weight y s * y r) * u^2) =
      ((weight x p * weight x q * x p^e * x q^g) *
       (weight y r * weight y s * y r^i * y s^h) * u)^2 := by
  rw [act,AddMonoidHom.comp_apply,V.L.dual yin V.yd V.ye,V.L.pair xin V.le V.lg,
    mul_comm (_^2),mul_assoc,← mul_pow,V.U.constant _ _ (d_sq _ _) (d_sq _ _),
    V.U.pair yin V.li V.lh]
  ring

def Binary (C : Kernel a b) := ∀ p q, C p q ^ 2 = C p q

theorem spoke_binary (G : B1 a b 1) : Binary (spoke G) := by
  intro p q
  have bit (z : F) : z^2 = z := (show ∀ z : F, z^2=z by decide) z
  simp only [spoke,Mixed.entry,CharTwo.add_sq,← map_pow,bit]

theorem col_binary (G : B1 a b 1) : Binary (col G) := by
  intro p q
  have bit (z : F) : z^2 = z := (show ∀ z : F, z^2=z by decide) z
  unfold col
  split <;> simp [rect,Mixed.entry,← map_pow,bit]

set_option maxHeartbeats 800000 in
theorem Operator.fold_atom {C : Kernel a b} (hc : Binary C) (A : Poly a b) (u v : Bool) :
    V.act (fold C (mono (if u then 0 else 1) (if v then 0 else 1)
       (if u then 1 else 0) (if v then 1 else 0) * A^2)) =
      (fold C (mono (if u then g else e) (if v then h else i)
       (if u then e else g) (if v then i else h) * A))^2 := by
  simp only [fold_apply,map_sum,CharTwo.sum_sq,at_mul,at_mono]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have sq : atPair p q (A^2) = (atPair p q A)^2 := by rw [sq,at_mul,sq]
  rw [sq,← hc p q]
  let m := if u then q.1 else p.1
  let n := if u then p.1 else q.1
  let r := if v then q.2 else p.2
  let s := if v then p.2 else q.2
  apply Eq.trans _ ((V.atom m n r s (C p q * atPair p q A)).trans _)
  · congr 1
    cases u <;> cases v <;> simp [m,n,r,s,wt,mul_pow] <;> ac_rfl
  · rw [hc]
    cases u <;> cases v <;> simp [m,n,r,s,wt] <;> congr 1 <;> ac_rfl

#print axioms Operator.fold_atom
end
end Harborth.ThreeOdd47.Slot.First
