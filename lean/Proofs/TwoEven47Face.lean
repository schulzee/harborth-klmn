import TwoEven47Interp
import TwoEven47Bridge
import TwoEven47QBound
import TwoEven47Quotient
namespace Harborth.TwoEven47
open Even47 Finset Polynomial Harborth.EvenStage.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ}
def front (t : ℕ) (f : PolyBox a d j) (i : Left (a+d) t) : (K a d)[X] :=
  ∑ r : Box a d j, if r.2.2 = i.1 then
     C ((f r).coeff i.2.val) * X ^ (r.1.val + r.2.1.val) else 0

theorem front_low (f : PolyBox a d j) (i : Left (a+d) t) :
    (front t f i).degree < ↑(a+d-1) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro r _
  split
  · rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by norm_cast; omega)
  exact Submodule.zero_mem _

def face (y : Fin n → K a d) (f : PolyBox a d j) (z : K a d) (c : Fin n) (r : T a d) :=
  ∑ i, (f i).eval (y c) * z ^ (i.1.val+i.2.1.val) * lam r ^ i.2.2.val

theorem front_at (y : Fin n → K a d) {f : PolyBox a d j}
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (z : K a d) (c : Fin n) (r : T a d) :
    ∑ i : Left (a+d) t, lam r ^ i.1.val * y c ^ i.2.val * (front t f i).eval z =
      face y f z c r := by
  have e (i : Box a d j) : (f i).eval (y c) = ∑ m : Fin t, (f i).coeff m.val * y c ^ m.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp hf i)) (y c)
  simp only [front,eval_finsetSum,mul_sum]
  rw [sum_comm]
  unfold face
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,sum_comm,e,sum_mul,sum_mul]
  apply sum_congr rfl
  intro m _
  simp only [apply_ite (eval z),eval_zero,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,
    eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem restore_pow {k : ℕ} {x : A k → K a d} (hx : Function.Injective x)
    {l : ℕ} (hl : l < k) (z : K a d) :
    ∑ p, (basis x p).eval z * x (fstHalf p)^l = z^l := by
  simpa using restore x hx (X^l) (by rw [degree_X_pow]; exact_mod_cast hl) z

theorem faceA (y : Fin n → K a d) (f : PolyBox a d j) (p : A a) (c : Fin n) (r : T a d) :
    ∑ q, (basis u q).eval (s p) * corner y f p (fstHalf q) c r = face y f (s p) c r := by
  simp only [corner,Cube.value,mul_sum,ev_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,← restore_pow (uy (a:=a) (d:=d)) (show i.2.1.val < d by omega) (s p),
    mul_sum,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem faceB (y : Fin n → K a d) (f : PolyBox a d j) (q : A d) (c : Fin n) (r : T a d) :
    ∑ p, (basis s p).eval (u q) * corner y f (fstHalf p) q c r = face y f (u q) c r := by
  simp only [corner,Cube.value,mul_sum,ev_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,← restore_pow (sx (a:=a) (d:=d)) (show i.1.val < a by omega) (u q),
    sum_mul,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

#print axioms front_at
#print axioms faceA
#print axioms faceB
end
end Harborth.TwoEven47
