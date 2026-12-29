import TenSquareTrace
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

variable (D : Data K 9 10) (J : Arr K)
variable [CharP K 2] (r : Row) (t : Col) (adj : Adjacency D.matrix)
    (tr : (D.along (root r t)).ColumnTrace (m:=4) (n:=5) adj (eval J))
    (F : Col → Tri K 9)
    (fac : ∀ i s y, eval J (D.u i) s (D.u i) y = (s+y)*Tri.value (F i) s y)
variable (A : Polynomial K) (ha : A.natDegree ≤ 2)
variable (n : ℕ) (hn : n ≤ 4)
    (g0 : ∀ q k l : ℕ, q ≤ 4 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => colStrip J 6 s v y * v^q * (s^k*y^l+s^l*y^k)) = 0)
    (d0 : n = 4 → ∀ q k l : ℕ, q ≤ 2 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => A.eval v * colStrip J 5 s v y * v^q * (s^k*y^l+s^l*y^k)) = 0)
include ha g0

omit [CharP K 2] in
lemma hG (q k l : ℕ) (hq : q ≤ 2) (hk : k ≤ 4) (hl : l ≤ 2) :
    HH D r t (fun s v y => A.eval v * colStrip J 6 s v y * v^q * (s^k*y^l+s^l*y^k)) = 0 := by
  trans ∑ a : Fin 3, A.coeff a.val * HH D r t (fun s v y =>
    colStrip J 6 s v y * v^(q+a.val) * (s^k*y^l+s^l*y^k))
  · simp only [HH,poly_eq A _ ha,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [pow_add]; ring
  · exact sum_eq_zero fun a _ => by rw [g0 _ _ _ (by omega) hk hl,mul_zero]

include hn d0
omit [CharP K 2] in
lemma horiz (p q k l : ℕ) (hp : p ≤ n) (hq : q ≤ 2) (hk : k ≤ 4) (hl : l ≤ 2) :
    HH D r t (fun s v y => A.eval v * colSample D J p s v y * v^q * (s^k*y^l+s^l*y^k)) = 0 := by
  rcases (show p ≤ 2 ∨ p=3 ∨ p=4 by omega) with h|rfl|rfl
  · simp [colSample,col_low D J _ _ _ p (by omega),HH]
  · simp only [colSample,col_top]
    exact hG D J r t A ha g0 q k l hq hk hl
  · have e := d0 (by omega) q k l hq hk hl
    have f := hG D J r t A ha g0 q k l hq hk hl
    trans HH D r t (fun s v y => A.eval v * colStrip J 5 s v y * v^q * (s^k*y^l+s^l*y^k)) +
        (∑ i, D.u i) * HH D r t (fun s v y =>
          A.eval v * colStrip J 6 s v y * v^q * (s^k*y^l+s^l*y^k))
    · simp only [HH,colSample,col_next,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    · rw [e,f,mul_zero,add_zero]

include tr fac
lemma wz_value (p q k l : ℕ) (hp : p ≤ n) (hq : q ≤ 2) (hk : k ≤ 4) (hl : l ≤ 2) :
    wz D adj F A p q k l =
      VV D r (fun u v y => A.eval v * sample D J k u v y * (u^p*v^q*y^l)) := by
  rw [trace_poly D J r t adj tr F fac A ha p q k l (by omega) hq hk hl,split_path]
  conv_rhs => rw [← zero_add (VV _ _ _),← horiz D J r t A ha n hn g0 d0 p q k l hp hq hk hl]
  congr 1
  · congr 1
    funext s v y
    simp only [colSample,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · congr 1
    funext u v y
    have e := row_low D J u v y l (by omega)
    trans A.eval v * sample D J k u v y * (u^p*v^q*y^l) +
      A.eval v * sample D J l u v y * (u^p*v^q*y^k)
    · simp only [sample,mul_sum,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    · simp only [sample,e,mul_zero,zero_mul,add_zero]

end
end Harborth.EvenStage.Ten.Square

