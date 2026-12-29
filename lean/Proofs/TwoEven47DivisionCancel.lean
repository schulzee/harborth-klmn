import TwoEven47DivisionMask

/-! R95 Step 5. Convolution about the middle index and reflection. -/
namespace Harborth.TwoEven47.Inject.Division
open Harborth.Even47 (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem direct (H : Regular G T) (j : ℕ) :
    ∑ r ∈ range (2*j), test G T (r+1) (coeffs T (2*j-(r+1))) =
      M G (xi * X 3 * shift T j ^ 2) + test G T (2*j) (shift T 0) := by
  have c := center_sum (fun i => shift T i * shift T (2*j-i)) j (by
    intro p q e; rw [show 2*j-p=q by omega,show 2*j-q=p by omega,mul_comm])
  rw [sum_range_succ',Nat.sub_zero,show 2*j-j=j by omega,mul_comm (shift T 0)] at c
  have z := mirror (fun r => shift T (r+1) * (theta * next T (2*j-(r+1)))) j (by
    intro p q e
    rw [show 2*j-(p+1)=q by omega,show 2*j-(q+1)=p by omega,shift_next H p,shift_next H q]
    ring)
  have e (i : ℕ) : coeffs T i = shift T i + theta * next T i := by
    rw [step H i,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold test
  simp only [mul_assoc (xi * X 3)]
  rw [← map_sum,← mul_sum]
  simp only [e,mul_add (shift T _),sum_add_distrib,z,add_zero]
  rw [sq,← c,mul_add,map_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]

set_option maxHeartbeats 750000 in
theorem reflected_term (H : Regular G T) (r i : ℕ) :
    test G T (r+1) (rev (coeffs T i)) =
    test G T (r+1) (rev (shift T i)) + M G (xi * X 1 * shift T r * rev (shift T (i+1))) := by
  have z := free_rev (j:=i+1) H (by omega)
    (span_mono (by intros; omega) (coeffs_mem H r))
  have ha : rev (shift T i) = rev (coeffs T i) + theta * rev (next T i) := by
    rw [step H i]
    simp only [rev,theta,v,map_add,map_mul,rename_X,show flip 0=2 from rfl,
      show flip 1=3 from rfl,show flip 2=0 from rfl,show flip 3=1 from rfl]
    ring
  have hb : rev (shift T (i+1)) = X 3 * rev (next T i) := by
    rw [shift_next H,rev,map_mul,rename_X]; rfl
  unfold test
  rw [← add_zero (M G (_ * rev (coeffs T i))),← z,← map_add,← map_add,
    ha,hb,step H r,shift_next H r]
  congr 1
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem telescope {k : Type} [CommRing k] [CharP k 2] (f : ℕ → k) (n : ℕ) :
    ∑ i ∈ range n, (f (i+1) + f i) = f n + f 0 := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,add_comm (f (n+1)),add_add_add_comm,CharTwo.add_self_eq_zero,
      zero_add,add_comm]

theorem reflected (H : Regular G T) (n : ℕ) (hn : 0 < n) :
    ∑ r ∈ range n, test G T (r+1) (rev (coeffs T (n-(r+1)))) =
      test G T n (rev (shift T 0)) + M G (xi * X 1 * shift T 0 * rev (shift T n)) := by
  let F (r : ℕ) := if r=0 then M G (xi * X 1 * shift T 0 * rev (shift T n))
    else test G T r (rev (shift T (n-r)))
  have e : F n = test G T n (rev (shift T 0)) := by simp [F,hn.ne']
  rw [← e,show M G (xi * X 1 * shift T 0 * rev (shift T n)) = F 0 from rfl,← telescope]
  refine sum_congr rfl fun r h => ?_
  have l := mem_range.mp h
  rw [reflected_term H,show F (r+1) = test G T (r+1) (rev (shift T (n-(r+1)))) by simp [F],
    show n-(r+1)+1=n-r by omega]
  congr 1
  by_cases z : r=0
  · simp [F,z]
  unfold F
  rw [if_neg z,test,← CharTwo.add_eq_zero,← map_add]
  apply Eq.trans _ (cross (i:=r) (j:=n-r) H (by omega) (by omega))
  congr 1
  unfold wz xi
  ring

#print axioms direct
#print axioms reflected
end
end Harborth.TwoEven47.Inject.Division
