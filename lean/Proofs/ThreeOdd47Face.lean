import ThreeOdd47Interp
import TwoEven47Bridge
import TwoEven47QBound
import TwoEven47Quotient
namespace Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ}
def front (t : ℕ) (f : PolyBox l m a d) (i : Left (a+d+1) t) : (K a d)[X] :=
  ∑ r : Box l m (a+d+1), if r.2.2 = i.1 then
     C ((f r).coeff i.2.val) * X ^ (r.1.val + r.2.1.val) else 0

theorem front_low (hs : l+m ≤ a+d+1) (f : PolyBox l m a d) (i : Left (a+d+1) t) :
    (front t f i).degree < ↑(a+d+1-1) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro r _
  split
  · rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by norm_cast; omega)
  exact Submodule.zero_mem _

def face (w : Fin n → K a d) (f : PolyBox l m a d) (z : K a d) (c : Fin n) (r : T a d) :=
  ∑ i, (f i).eval (w c) * z ^ (i.1.val+i.2.1.val) * lam r ^ i.2.2.val

theorem front_at (w : Fin n → K a d) {f : PolyBox l m a d}
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (z : K a d) (c : Fin n) (r : T a d) :
    ∑ i : Left (a+d+1) t, lam r ^ i.1.val * w c ^ i.2.val * (front t f i).eval z =
      face w f z c r := by
  have e (i : Box l m (a+d+1)) : (f i).eval (w c) = ∑ m : Fin t, (f i).coeff m.val * w c ^ m.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp hf i)) (w c)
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

theorem restore_pow (o : Bool) {k : ℕ} {x : O k → K a d} (hx : Function.Injective x)
    {l : ℕ} (hl : l < side k o) (z : K a d) :
    ∑ p, (basis o x p).eval z * x (fstHalf o p)^l = z^l := by
  simpa using restore o x hx (X^l) (by rw [degree_X_pow]; exact_mod_cast hl) z

theorem faceA (o : Bool) (hm : m ≤ side d o) (w : Fin n → K a d) (f : PolyBox l m a d) (p : O a) (c : Fin n) (r : T a d) :
    ∑ q, (basis o y q).eval (x p) * corner w f p (fstHalf o q) c r = face w f (x p) c r := by
  simp only [corner,value,RingHom.id_apply,mul_sum,ev_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,← restore_pow o (yin (a:=a) (h:=d)) (show i.2.1.val < side d o by omega) (x p),
    mul_sum,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem faceB (o : Bool) (hl : l ≤ side a o) (w : Fin n → K a d) (f : PolyBox l m a d) (q : O d) (c : Fin n) (r : T a d) :
    ∑ p, (basis o x p).eval (y q) * corner w f (fstHalf o p) q c r = face w f (y q) c r := by
  simp only [corner,value,RingHom.id_apply,mul_sum,ev_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,← restore_pow o (xin (a:=a) (h:=d)) (show i.1.val < side a o by omega) (y q),
    sum_mul,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

#print axioms front_at
#print axioms faceA
#print axioms faceB
end
end Harborth.ThreeOdd47.Mixed

