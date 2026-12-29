import ThreeOdd47TransferCorner
import ThreeOdd47FirstDirect

/-! R96 §8.14. The two boundaries of the reflected convolution. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem rev_d (H : Lift G S ∨ Central G S) (i : ℕ) :
    rev (totalY S i) = rev (totalD S i) + theta * back S i := by
  rw [back_eq H,totalY,totalD,step (stopA H) i,step (stopB H) i]
  simp only [rev,theta,v,map_add,map_mul,rename_X,show flip 0=2 from rfl,show flip 1=3 from rfl,
    show flip 2=0 from rfl,show flip 3=1 from rfl]
  ring

theorem rev_y (H : Lift G S ∨ Central G S) (i : ℕ) :
    rev (totalY S (i+1)) = X 3 * back S i := by
  rw [back_eq H,totalY,shift_next (stopA H) i,shift_next (stopB H) i]
  simp only [rev,map_add,map_mul,rename_X,show flip 1=3 from rfl,show flip 3=1 from rfl]
  ring

theorem theta_x (H : Lift G S ∨ Central G S) (r : ℕ) :
    theta * totalX S (r+1) = X 1 * (totalX S r + totalC S r) := by
  unfold totalX totalC
  rw [shift_next (stopA H) r,shift_next (stopB H) r,step (stopA H) r,step (stopB H) r]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem reflected_term (H : Lift G S ∨ Central G S) (r i : ℕ) :
    test G S (r+1) (rev (totalD S i)) =
      test G S (r+1) (rev (totalY S i)) + test G S r (rev (totalY S (i+1))) +
      M G (X 1 * coeffs S.B r * rev (coeffs S.A i)) := by
  rw [← back_corner H,← add_zero (_ + _ + _),← back_zero H r i]
  unfold test
  rw [← map_add,← map_add,← map_add,rev_y H,rev_d H,mul_add,
    show xi * totalX S (r+1) * (theta * back S i) =
      xi * (theta * totalX S (r+1)) * back S i by ac_rfl,theta_x H]
  congr 1
  unfold xi wz
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem telescope {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (n : ℕ) :
    ∑ r ∈ range n, (f (r+1) + f r) = f n + f 0 := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,add_add_add_comm,add_comm (f 0),add_add_add_comm,
      CharTwo.add_self_eq_zero,zero_add]

theorem reflected (H : Lift G S ∨ Central G S) (j : ℕ) :
    ∑ r ∈ range (2*j), test G S (r+1) (rev (totalD S (2*j-(r+1)))) =
      test G S (2*j) (rev (totalY S 0)) + test G S 0 (rev (totalY S (2*j))) +
      ∑ r ∈ range (2*j), M G (X 1 * coeffs S.B r * rev (coeffs S.A (2*j-(r+1)))) := by
  simp only [reflected_term H]
  rw [sum_add_distrib]
  congr 1
  have eq := telescope (fun r => test G S r (rev (totalY S (2*j-r)))) (2*j)
  rw [Nat.sub_self,Nat.sub_zero] at eq
  rw [← eq]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  rw [show 2*j-(r+1)+1=2*j-r by omega]

#print axioms reflected
end
end Harborth.ThreeOdd47.Slot.First

