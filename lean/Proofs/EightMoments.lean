import EightStrip
import PoleCoefficientsMoments
/-! Tier two isolates the upper row strip on eight columns. -/
namespace Harborth.EvenStage.Eight
open Finset OrderOne.Shift Harborth.Paper1 Harborth.PoleCoefficients
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m : ℕ} (D : Data K (2*m+1) 8)
    (J : Arr K m)
set_option maxHeartbeats 1700000

lemma col_zero (s v y : K) :
    (∑ i, lagrangeWeight D.u i * (D.u i+v) * eval J (D.u i) s v y) = 0 := by
  simp only [eval,OrderOne.Shift.val,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun g _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun h _ => ?_
  have eq := difference_sum D.hu v 0 f.val (by have := f.isLt;omega)
  simp only [if_neg (show 0+f.val+2 ≠ 8 by have := f.isLt;omega),CharTwo.sub_eq_add] at eq
  rw [← zero_mul (J f g e h * v^g.val * s^e.val * y^h.val),← eq,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma row_top (hm : 4 ≤ m) (u v y : K) :
    (∑ a, lagrangeWeight D.x a * D.x a^(m-2) * (D.x a+y) * eval J u (D.x a) v y)
      = strip J (m+1) u v y := by
  simp only [eval,OrderOne.Shift.val,mul_sum,strip]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  have id := difference_sum D.hx y (m-2) e.val (by have := e.isLt;omega)
  simp only [CharTwo.sub_eq_add,show (m-2+e.val+2=2*m+1) = (e.val=m+1) by apply propext;omega] at id
  have e1 := congrArg (· * (J f g e h * u^f.val * v^g.val * y^h.val)) id
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at e1
  refine Eq.trans ?_ e1
  exact sum_congr rfl fun _ _ => by ring

def keyInput (J : Arr K m) (t l : ℕ) (u s v y : K) :=
  (u+v)*(s+y)*eval J u s v y * u^0 * v^t * s^(m-2) * y^l

lemma hpart (A : Fin (2*m+1) → Fin (2*m+1) → Fin 8 → K) (t l : ℕ) :
    D.quad (fun a _ b j => A a b j) (keyInput J t l) = 0 := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← zero_mul (lagrangeWeight D.x a * lagrangeWeight D.x b * lagrangeWeight D.u j *
    A a b j * (D.x a+D.x b) * (D.u j)^t * (D.x a)^(m-2) * (D.x b)^l),
    ← col_zero D J (D.x a) (D.u j) (D.x b),sum_mul]
  exact sum_congr rfl fun i _ => by unfold keyInput; ring

lemma vpart (hm : 4 ≤ m) (r : Fin (2*m+1)) (t l : ℕ) :
    D.quad (fun _ i b j => D.matrix r i b j) (keyInput J t l) =
      V D (fun b i j => D.bit r i b j) (fun u v y => (u+v)*strip J (m+1) u v y * v^t * y^l) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,V]
  rw [sum_comm]
  conv_rhs => arg 2; ext; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← row_top D J hm]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun a _ => by unfold keyInput Data.matrix; ring

lemma Fits.emom (hm : 4 ≤ m) (r : Fin (2*m+1)) (c : Fin 8)
    (h : Fits (D.along (root r c)) J) :
    Eight.emom D (fun a i j => D.bit r i a j) (primary J) := by
  intro t l ht hl
  have vv := vpart D J hm r t l
  simp_rw [h.strip_top] at vv
  rw [← vv]
  have key := h.keys 2 le_rfl 0 t (m-2) l (by decide) (by omega) (by omega) hl
  let A := fun a b j => D.matrix a c b j - D.matrix r c b j
  have eq : D.quad (fun a _ b j => A a b j) (keyInput J t l) +
      D.quad (fun _ i b j => D.matrix r i b j) (keyInput J t l) = 0 := by
    refine Eq.trans ?_ key
    simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,Data.along,Data.replaceLift,
      lift_root,keyInput,A,mul_add,add_mul,sum_add_distrib]
  rw [hpart,zero_add] at eq
  exact eq

#print axioms Fits.emom
end
end Harborth.EvenStage.Eight
