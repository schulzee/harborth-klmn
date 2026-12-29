import OddTwoLateDefs
import EvenStageDiagPath

namespace Harborth.EvenStage.OddTwo.Late
open Finset
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J B : Arr K a d}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
set_option maxHeartbeats 1600000

lemma cyclic (c : cap i J) {p k : ℕ} (q l : ℕ) (hp : p+4 ≤ d) (hk : k+2 ≤ a+i) :
    E (D.along (root r t)) J p q k l = 0 := by
  let M (f g e h : ℕ) : Func K :=
    mono (f+p+1) (e+k) (g+q) (h+l) + mono (f+p) (e+k) (g+q+1) (h+l)
  have eq : (fun u s v y => (u+v)*eval J u s v y*u^p*v^q*s^k*y^l) =
      ∑ f, ∑ g, ∑ e, ∑ h, J f g e h • M f.val g.val e.val h.val := by
    funext u s v y
    simp only [eval,OrderOne.Shift.val,mul_sum,sum_mul,Finset.sum_apply,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,M,mono,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  change D.quad (lift D.matrix (root r t))
    (fun u s v y => (u+v)*eval J u s v y*u^p*v^q*s^k*y^l) = 0
  rw [eq]
  simp only [map_sum]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  by_cases z : J f g e h = 0
  · simp [z]
  have cp := c f g e h z
  simp only [bounds,Cap,Side] at cp
  unfold M
  rw [map_smul,map_add,D.quad_mono,D.quad_mono,Data.prodTest,Data.prodTest,
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),zero_add,smul_zero]

lemma shift (dv : div J B) (p q k l : ℕ) :
    E D J p q k l = E D B p q (k+1) l + E D B p q k (l+1) := by
  simp only [E,← map_add]
  congr 1
  funext u s v y
  unfold div at dv
  simp only [dv,Pi.add_apply,pow_succ]
  ring

lemma initial (fit : Fits D J) {p q k l : ℕ} (hp : p < d) (hq : q < d)
    (hk : k ≤ a) (hl : l ≤ a) :
    E D J p q (k+1) l + E D J p q k (l+1) = 0 := by
  refine Eq.trans ?_ (fit.keys 0 (by omega) p q k l (by omega) (by omega) (by omega) (by omega))
  simp only [E,← map_add]
  congr 1
  funext u s v y
  simp only [Pi.add_apply,pow_succ]
  ring

lemma fits_cap (fit : Fits D J) : cap 0 J := by
  intro p q k l h
  exact ⟨by omega, by omega,fit.cap p q k l h,fit.cap p q k l h⟩

lemma low_start (ha : 3 ≤ a) (fit : Fits (D.along (root r t)) J) :
    Low (D.along (root r t)) J := by
  intro p q k l hp hq hk hl
  have c := fits_cap _ fit
  induction k generalizing l with
  | zero => exact cyclic D r t c q l hp (by omega)
  | succ k ih =>
    by_cases h : k+1+2 ≤ a
    · exact cyclic D r t c q l hp (by omega)
    have key := fit.keys (a-(k+1)) (by omega) p q k l (by omega) (by omega) (by omega) (by omega)
    have e : E (D.along (root r t)) J p q (k+1) l +
        E (D.along (root r t)) J p q k (l+1) = 0 := by
      refine Eq.trans ?_ key
      simp only [E,← map_add]
      congr 1
      funext u s v y
      simp only [Pi.add_apply,pow_succ]
      ring
    rw [ih _ (by omega) (by omega),add_zero] at e
    exact e

lemma low_next (ha : 3 ≤ a) (c : cap (i+1) B) (dv : div J B)
    (lo : Low (D.along (root r t)) J) : Low (D.along (root r t)) B := by
  intro p q k l hp hq hk hl
  by_cases h : k+2 ≤ a+(i+1)
  · exact cyclic D r t c q l hp h
  obtain ⟨k,rfl⟩ : ∃ m, k=m+1 := ⟨k-1,by omega⟩
  have e := lo p q k l hp hq (by omega) (by omega)
  rw [shift _ dv,cyclic D r t c _ _ hp (by omega : k+2 ≤ a+(i+1)),add_zero] at e
  exact e

end
end Harborth.EvenStage.OddTwo.Late
