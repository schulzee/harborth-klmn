import ThreeOdd47Symmetric
import ThreeOdd47FirstExchange
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def squared (a b : ℕ) := span a b (fun x y s t =>
  x+s+1 < 4*a ∧ y+t+1 < 4*b ∧ x+t+1 < 2*a+2*b ∧ y+s+2 < 2*a+2*b)

theorem square_col {P J : Poly a b} (hp : P ∈ squared a b)
    (hz : ordered G P = 0) (hd : diag P = 0) (hj : J^2 = P + rev P) :
    fold (col G) (X 2 * X 1 * J^2) = M G (xi * X 1 * P + xi * X 3 * rev P) := by
  let t : Poly a b := X 0 * X 1 * P
  have ht : t ∈ span a b (fun x _ s _ => x+s < 4*a) := by
    unfold t
    rw [show (X 0 * X 1 : Poly a b) = mono 1 1 0 0 by simp [mono]]
    apply mono_span _ _ _ _ hp
    intros; omega
  have h0 : fold (col G) (t + rev t) = 0 := by
    rw [complement_col G ht,fold_diag]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    unfold t
    rw [at_mul,← diag_pair _ (p,q) P,hd,map_zero,mul_zero,mul_zero]
  have hc : fold (col G) (X 2 * X 1 * J^2 + xi * X 1 * P) = fold (col G) (t + rev t) := by
    apply col_same
    intro p q r
    rw [hj]
    simp only [t,map_add,rev_at,at_mul,at_X₀,at_X₁,at_X₂,at_xi]
    ring_nf
    simp [show (2:K a b) = 0 by simpa using CharP.cast_eq_zero (K a b) 2]
  have hm : xi * X 1 * P ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b) := by
    apply span_mul xiY_mem hp
    intros; omega
  have hv : ordered G (xi * X 1 * P) = 0 := by rw [mul_comm]; exact ordered_mul G hz _
  have hx : xi ∣ (xi * X 1 * P) := ⟨X 1 * P,by ring⟩
  rw [map_add,h0,CharTwo.add_eq_zero,← R_col G hv hx,mask_rule G hm hx,← map_add] at hc
  rw [rev_mul,rev_mul,show rev (xi : Poly a b) = xi by simp [rev,xi,flip,rename_X,add_comm],
    show rev (X 1 : Poly a b) = X 3 by simp [rev,flip,rename_X]] at hc
  exact hc

#print axioms square_col
end
end Harborth.ThreeOdd47.Slot
