import OddTwoStarMoment
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
set_option maxHeartbeats 1600000

variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d)) (J : Arr K a d)
    (fit : Fits (D.along (root r c)) J) (ha : 3 ≤ a) (hd : 3 ≤ d)
include fit

lemma sum_key (b p k t l : ℕ) (hb : b ≤ 2) (hp : p+b < d) (hk : k+b ≤ a)
    (ht : t < d+b) (hl : l ≤ a+b) :
    U D c (cx D J p) k t l + V D r c (rx D J k) p t l = 0 := by
  have sp (a i q j) : (D.along (root r c)).lift a i q j =
      D.matrix a c q j + (D.matrix r i q j - D.matrix r c q j) := by
    simp only [Data.along,Data.replaceLift,lift_root]; ring
  rw [← fit.keys b hb p t k l hp ht hk hl]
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
include ha hd

lemma top_key (k t l : ℕ) (hk : k+3 ≤ a) (ht : t < d+2) (hl : l ≤ a+2) :
    U D c (top J) k t l = 0 := by
  have z := sum_key D r c J fit 2 (d-3) k t l le_rfl (by omega) (by omega) ht hl
  have cx' : cx D J (d-3) = top J := by
    funext s v y; rw [cx_small D J hd _ (by omega),if_pos (by omega)]
  have rx' : rx D J k = fun _ _ _ => 0 := by
    funext u v y; rw [rx_small D J ha _ (by omega),if_neg (by omega)]
  simpa [cx',rx',V,Vsum] using z

lemma mid_key (k t l : ℕ) (hk : k+3 ≤ a) (ht : t < d+1) (hl : l ≤ a+1) :
    U D c (fun s v y => mid J s v y + (v + ∑ i, D.u i)*top J s v y) k t l = 0 := by
  have z := sum_key D r c J fit 1 (d-2) k t l (by omega) (by omega) (by omega) ht hl
  have cx' := funext fun s => funext fun v => funext fun y => cx_high D J hd s v y
  have rx' : rx D J k = fun _ _ _ => 0 := by
    funext u v y; rw [rx_small D J ha _ (by omega),if_neg (by omega)]
  simpa [cx',rx',V,Vsum] using z

lemma row_key (p t l : ℕ) (hp : p+4 ≤ d) (ht : t < d+2) (hl : l ≤ a+2) :
    V D r c (row J) p t l = 0 := by
  have z := sum_key D r c J fit 2 p (a-2) t l le_rfl (by omega) (by omega) ht hl
  have cx' : cx D J p = fun _ _ _ => 0 := by
    funext s v y; rw [cx_small D J hd _ (by omega),if_neg (by omega)]
  have rx' : rx D J (a-2) = row J := by
    funext u v y; rw [rx_small D J ha _ (by omega),if_pos (by omega)]
  simpa [cx',rx',U,Hsum] using z

lemma key_eq (t l : ℕ) (ht : t < d) (hl : l ≤ a) :
    U D c (mid J) (a-2) t l + U D c (top J) (a-2) (t+1) l +
    (∑ i, D.u i)*U D c (top J) (a-2) t l + V D r c (row J) (d-2) t l = 0 := by
  have z := sum_key D r c J fit 0 (d-2) (a-2) t l (by omega) (by omega) (by omega) ht hl
  rw [← z]
  have rx' : rx D J (a-2) = row J := by
    funext u v y; rw [rx_small D J ha _ (by omega),if_pos (by omega)]
  rw [rx']
  congr 1
  simp only [U,Hsum,cx_high D J hd,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun j _ => ?_
  ring
#print axioms key_eq
#print axioms top_key
#print axioms row_key
end
end Harborth.EvenStage.OddTwo.Star
