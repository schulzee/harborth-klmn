import TenDefs
import SevenColumnDefs
/-! §10. Transport through the two available high row powers and three
high column powers to the cyclic range. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col)
    {J : Arr K}

def rawTest (D : Data K 9 10) (W : Func K) (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => W u s v y * u^p * v^q * s^k * y^l)

lemma raw_zero (J : Arr K) (p q k l : ℕ) (hk : k ≤ 2)
    (hp : p ≤ 2 ∨ p ≤ 3 ∧ colStrip J 6 = 0) :
    rawTest (D.along (root r t)) (eval J) p q k l = 0 := by
  let B i j a b := if p ≤ 2 ∨ (i : I 6).val < 6 then J i j a b else 0
  have e : (fun u s v y => eval J u s v y * u^p * v^q * s^k * y^l) =
      ∑ i, ∑ j, ∑ a, ∑ b, B i j a b •
        (mono (i.val+p) (a.val+k) (j.val+q) (b.val+l) : Func K) := by
    funext u s v y
    have z : (if p ≤ 2 then 0 else colStrip J 6 s v y) * u^6 * u^p * v^q * s^k * y^l = 0 := by
      rcases hp with h|⟨_,h⟩ <;> simp [h]
    rw [← sub_zero (eval J u s v y * _ * _ * _ * _),← z]
    simp only [eval,val,colStrip,mono,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pow_add]
    by_cases h : p ≤ 2
    · simp only [if_true,B,h,true_or,zero_mul,sub_zero,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [if_false,B,h,false_or,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hi := i.isLt
    unfold I at *
    by_cases g : i.val = 6
    · simp only [g,if_true,lt_self_iff_false,if_false]; ring
    simp only [if_neg g,if_pos (by omega : i.val < 6)]
    ring
  change D.quad (lift D.matrix (root r t)) _ = _
  rw [e,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_smul]
  by_cases g : p ≤ 2 ∨ i.val < 6
  · have hi : i.val < 7 := i.isLt
    have ha : a.val < 6 := a.isLt
    rw [D.quad_mono,Data.prodTest,
      lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),smul_zero]
  simp [B,g]

def colE (D : Data K 9 10) (W : Func K) (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => (s+y)*W u s v y*u^p*v^q*s^k*y^l)
def rowE (D : Data K 9 10) (W : Func K) (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => (u+v)*W u s v y*u^p*v^q*s^k*y^l)

lemma col_base (J : Arr K) (p q k l : ℕ) (hp : p ≤ 2) (hk : k ≤ 1) :
    colE (D.along (root r t)) (eval J) p q k l = 0 := by
  refine Eq.trans ?_ ((congrArg₂ (· + ·)
    (raw_zero D r t J p q (k+1) l (by omega) (.inl hp))
    (raw_zero D r t J p q k (l+1) (by omega) (.inl hp))).trans (zero_add _))
  rw [colE,rawTest,rawTest,← map_add]
  congr 1; funext u s v y; simp only [Pi.add_apply,pow_succ]; ring

lemma row_base (gz : colStrip J 6 = 0) (p q k l : ℕ) (hp : p ≤ 2) (hk : k ≤ 2) :
    rowE (D.along (root r t)) (eval J) p q k l = 0 := by
  refine Eq.trans ?_ ((congrArg₂ (· + ·)
    (raw_zero D r t J (p+1) q k l hk (.inr ⟨by omega,gz⟩))
    (raw_zero D r t J p (q+1) k l hk (.inl hp))).trans (zero_add _))
  rw [rowE,rawTest,rawTest,← map_add]
  congr 1; funext u s v y; simp only [Pi.add_apply,pow_succ]; ring

lemma col_shift (fit : Fits (D.along (root r t)) J)
    (p q k l : ℕ) (hp : p ≤ 5) (hs : p+q ≤ 9) (hk : k ≤ 1) (hl : l ≤ 1) :
    colE (D.along (root r t)) (eval J) p q k l = 0 := by
  induction p generalizing q with
  | zero => exact col_base D r t J _ _ _ _ (by omega) hk
  | succ p ih =>
    by_cases g : p+1 ≤ 2
    · exact col_base D r t J _ _ _ _ g hk
    have e := fit.keys (4-p) (by omega) p q k l (by omega) (by omega) (by omega) (by omega)
    have z := ih (q+1) (by omega) (by omega)
    refine Eq.trans ?_ ((congrArg₂ (· - ·) e z).trans (zero_sub _ |>.trans (neg_zero)))
    rw [colE,colE,← map_sub]
    congr 1; funext u s v y; simp only [Pi.sub_apply,pow_succ]; ring

lemma row_shift (fit : Fits (D.along (root r t)) J) (gz : colStrip J 6 = 0)
    (p q k l : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) (hk : k ≤ 4) (hs : k+l ≤ 8) :
    rowE (D.along (root r t)) (eval J) p q k l = 0 := by
  induction k generalizing l with
  | zero => exact row_base D r t gz _ _ _ _ hp (by omega)
  | succ k ih =>
    by_cases g : k+1 ≤ 2
    · exact row_base D r t gz _ _ _ _ hp g
    have e := fit.keys (3-k) (by omega) p q k l (by omega) (by omega) (by omega) (by omega)
    have z := ih (l+1) (by omega) (by omega)
    refine Eq.trans ?_ ((congrArg₂ (· - ·) e z).trans (zero_sub _ |>.trans (neg_zero)))
    rw [rowE,rowE,← map_sub]
    congr 1; funext u s v y; simp only [Pi.sub_apply,pow_succ]; ring

#print axioms row_shift
#print axioms col_shift
end
end Harborth.EvenStage.Ten
