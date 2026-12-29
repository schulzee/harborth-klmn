import TenFirst
import TenSplit

/-! §10, equation (mom). The first two nonzero column moments are
determined by the tier-two and tier-one keys, respectively. -/
namespace Harborth.EvenStage.Ten
open Finset OrderOne.Shift Harborth.Paper1
noncomputable section
variable {K : Type} [Field K]

variable [CharP K 2] {D : Data K 9 10} {J : Arr K} {r : Row} {t : Col}
set_option maxHeartbeats 1500000

lemma Fits.first (h : Fits (D.along (root r t)) J) (c p a q b : ℕ)
    (hc : c ≤ 2) (hp : p+c < 5) (ha : a ≤ 1) (hq : q < 5+c) (hb : b ≤ 4+c) :
    HH D r t (fun s v y => (s+y)*
      (∑ i, lagrangeWeight D.u i * D.u i^p * (D.u i+v) * eval J (D.u i) s v y) *
       s^a*v^q*y^b) = 0 := by
  let W : Func K := fun u s v y => (u+v)*(s+y)*eval J u s v y*u^p*v^q*s^a*y^b
  have key : D.quad (lift D.matrix (root r t)) W = 0 :=
    h.keys c hc p q a b hp hq (by omega) hb
  have vanish (u v y : K) : ∑ i, lagrangeWeight D.x i * W u (D.x i) v y = 0 := by
    rw [← zero_mul ((u+v)*u^p*v^q*y^b),← row_zero D J a ha u v y,sum_mul]
    exact sum_congr rfl fun i _ => by unfold W; ring
  rw [split_path] at key
  simp only [VV,vanish,mul_zero,sum_const_zero,add_zero] at key
  refine Eq.trans ?_ key
  unfold HH
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  simp only [W,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Fits.momG (h : Fits (D.along (root r t)) J) (a q b : ℕ)
    (ha : a ≤ 1) (hq : q ≤ 6) (hb : b ≤ 6) :
    HH D r t (fun s v y => (s+y)*colStrip J 6 s v y*s^a*v^q*y^b) = 0 := by
  simpa only [col_six] using h.first 2 2 a q b le_rfl (by decide) ha (by omega) hb

theorem Fits.momD (h : Fits (D.along (root r t)) J) (a q b : ℕ)
    (ha : a ≤ 1) (hq : q ≤ 5) (hb : b ≤ 5) :
    HH D r t (fun s v y => (s+y)*colStrip J 5 s v y*s^a*v^q*y^b) = 0 := by
  have key := h.first 1 3 a q b (by decide) (by decide) ha (by omega) hb
  simp only [col_five] at key
  have eq : HH D r t (fun s v y => (s+y)*colStrip J 5 s v y*s^a*v^q*y^b) +
      tau10 D * HH D r t (fun s v y => (s+y)*colStrip J 6 s v y*s^a*v^q*y^b) +
      HH D r t (fun s v y => (s+y)*colStrip J 6 s v y*s^a*v^(q+1)*y^b) = 0 := by
    refine Eq.trans ?_ key
    simp only [HH,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simpa only [h.momG a q b ha (by omega) (by omega),h.momG a (q+1) b ha (by omega) (by omega),
    mul_zero,add_zero] using eq

#print axioms Fits.momG
#print axioms Fits.momD

end
end Harborth.EvenStage.Ten
