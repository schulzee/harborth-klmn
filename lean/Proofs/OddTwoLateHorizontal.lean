import OddTwoBoxDefs
import OddTwoStarMoment

namespace Harborth.EvenStage.OddTwo.Late
open Harborth.Paper1 Harborth.PoleCoefficients Finset OddTwo.Star
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J B : Arr K a d}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))
set_option maxHeartbeats 1600000

lemma split_E (dv : div J B) (p k t l : ℕ) :
    E (D.along (root r c)) J p t k l =
      U D c (cx D B p) k t l + V D r c (rx D B k) p t l := by
  have sp (a i q j) : (D.along (root r c)).lift a i q j =
      D.matrix a c q j + (D.matrix r i q j - D.matrix r c q j) := by
    simp only [Data.along,Data.replaceLift,lift_root]; ring
  symm
  unfold E
  unfold div at dv
  simp only [dv]
  simp only [U,V,Hsum,Vsum,cx,rx,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,
    sp,show ∀ a b c d e : K, a*(b+(c-d))*e=a*b*e+a*(c-d)*e by intros; ring,
    sum_add_distrib,mul_sum]
  congr 1
  · refine sum_congr rfl fun a _ => sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Data.along,Data.replaceLift]; ring
  · rw [Tri.interchange,sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp only [Data.along,Data.replaceLift]; ring

variable [CharP K 2]

lemma vanish_rx (cp : cap (i+1) B) {k : ℕ} (hk : k+2 ≤ a+i) :
    rx D B k = fun _ _ _ => 0 := by
  funext u v y
  simp only [rx,eval,OrderOne.Shift.val,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun g _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun h _ => ?_
  by_cases z : B f g e h = 0
  · simp [z]
  have he := (cp f g e h z).1
  have m := difference_sum D.hx y k e.val (by omega)
  rw [if_neg (by omega)] at m
  simp only [CharTwo.sub_eq_add] at m
  rw [← zero_mul (B f g e h * u^f.val * v^g.val * y^h.val),← m,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma horizontal (hd : 3 ≤ d) (cp : cap (i+1) B) (dv : div J B)
    (bx : Boxes D r c B) {p k t l : ℕ} (hp : p+2 ≤ d) (hk : k+2 ≤ a+i)
    (ha : k ≤ a) (hl : l ≤ a+1) (ht : t < d+2) (mix : p+2=d → k < a ∧ t < d+1) :
    E (D.along (root r c)) J p t k l = 0 := by
  rw [split_E D r c dv,vanish_rx D cp hk]
  have z : V D r c (fun _ _ _ => 0) p t l = 0 := by simp [V,Vsum]
  rw [z,add_zero]
  by_cases h : p+2=d
  · obtain ⟨h₁,h₂⟩ := mix h
    have hi : cx D B p = fun s v y => mid B s v y + (v + ∑ i, D.u i)*top B s v y := by
      rw [show p=d-2 by omega]
      exact funext fun s => funext fun v => funext fun y => cx_high D B hd s v y
    rw [hi]
    trans U D c (mid B) k t l + U D c (top B) k (t+1) l +
      (∑ j, D.u j) * U D c (top B) k t l
    · simp only [U,Hsum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by rw [pow_succ]; ring
    rw [bx.2 _ _ _ h₁ h₂ hl,bx.1 _ _ _ ha (by omega) hl,bx.1 _ _ _ ha ht hl]
    simp
  have lo : cx D B p = fun s v y => if p+3=d then top B s v y else 0 :=
    funext fun s => funext fun v => funext fun y => cx_small D B hd p (by omega) s v y
  rw [lo]
  by_cases e : p+3=d
  · simpa only [e,ite_true] using bx.1 k t l ha ht hl
  simp [e,U,Hsum]

end
end Harborth.EvenStage.OddTwo.Late
