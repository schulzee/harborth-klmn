import Even47KeysTail
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

variable {U : ℕ → Slot a d}

theorem descend_wide (tw : Tower J U) (prev : Past D J c)
    (hp : p ≤ d) (hc : p+c < d+m) (he : e < a) (hg : g+p < 2*d) (hh : h+p < a+d) :
    hmon D (U m) p e g h = 0 := by
  induction p generalizing g m with
  | zero => exact hmon_zero D (tw.cap _) _ _ _
  | succ p ih =>
    cases m with
    | zero =>
      rw [tw.start]
      exact prev _ _ _ _ hc he hg (by omega)
    | succ m =>
      have t := hmon_rec D tw m p e g h (by omega)
      rw [ih (g:=g) (m:=m) (by omega) (by omega) (by omega) (by omega),
        ih (g:=g+1) (m:=m+1) (by omega) (by omega) (by omega) (by omega),add_zero] at t
      exact t.symm

theorem slide_wide {U : ℕ → Slot a d} (tw : Tower J U)
    (tests : HorizontalTests D (wSlot a d * J)) (m : ℕ)
    (hp : p < d) (hq : q+p < 2*d) (he : e < a) (hh : h+p < a+d) :
    hmon D (U m) p (e+1) q h = hmon D (U m) p e q (h+1) := by
  have z := descend_wide (tower_w tw) (c:=0) tests (m:=m) hp.le (by omega) he hq hh
  apply CharTwo.add_eq_zero.mp
  unfold hmon at *
  rw [← hh_split]
  refine Eq.trans (congrArg (HH D) ?_) z
  funext k r b t
  simp only [Pi.mul_apply,Pi.add_apply,wSlot,mono,pow_succ]; ring

theorem move_wide {U : ℕ → Slot a d} (tw : Tower J U)
    (tests : HorizontalTests D (wSlot a d * J)) (m : ℕ)
    (hp : p < d) (hq : q+p < 2*d) {b t : ℕ} (he : e ≤ a) (hh : h+p ≤ a+d)
    (ht : t+p ≤ a+d) (hle : b ≤ e) (hs : e+h=b+t) :
    hmon D (U m) p e q h = hmon D (U m) p b q t := by
  induction e generalizing h with
  | zero => rw [show b=0 by omega,show t=h by omega]
  | succ e ih =>
    by_cases eq : b=e+1
    · rw [eq,show t=h by omega]
    rw [slide_wide tw tests m hp hq (by omega : e < a) (by omega : h+p < a+d)]
    exact ih (by omega) (by omega) (by omega) (by omega)

theorem move_both (tw : Tower J U)
    (tests : HorizontalTests D (wSlot a d * J)) (m : ℕ)
    (hp : p < d) (hq : q+p < 2*d) {b t : ℕ} (he : e ≤ a) (hh : h+p ≤ a+d)
    (hb : b ≤ a) (ht : t+p ≤ a+d) (hs : e+h=b+t) :
    hmon D (U m) p e q h = hmon D (U m) p b q t := by
  rcases le_total b e with hle|hle
  · exact move_wide tw tests m hp hq he hh ht hle hs
  · exact (move_wide tw tests m hp hq hb ht hh hle hs.symm).symm

def tailCap (a d : ℕ) (z : Powers) :=
  colCap d z ∧ z.s+z.y+3 ≤ 2*a ∧ z.u+z.y+3 ≤ a+d ∧ (a ≤ z.s → z.u < d)

def clipped (a : ℕ) (z : Powers) : Powers :=
  ⟨z.u,min a z.s,z.v,z.y+1+(z.s-a)⟩

theorem clipped_eval (tw : Tower J U) (tests : HorizontalTests D (wSlot a d * J)) (m : ℕ)
    (z : Powers) (hc : tailCap a d z) :
    pairH D (U m) (mono (clipped a z)) = pairH D (U m) (mono (balanced a z)) := by
  rw [pairH_mono,pairH_mono]
  simp only [clipped,balanced]
  unfold tailCap colCap at hc
  by_cases h : z.s < a ∧ z.y+1 < a
  · rw [balance,if_pos h,min_eq_right h.1.le,Nat.sub_eq_zero_of_le h.1.le,add_zero]
  have t := balance_sum a z.s (z.y+1)
  have b := balance_lt (a:=a) (e:=z.s) (h:=z.y+1) (by omega)
  apply move_both tw tests m <;> omega

theorem clipped_tail (z : Powers) (hz : z.s < 2*a) :
    mono (clipped a z) = Yslot a d * mono z + wSlot a d * Yslot a d * rowTail a d (mono z) := by
  rw [rowTail_mono z hz]
  funext k r b t
  simp only [mono,clipped,Pi.mul_apply,Pi.add_apply,wSlot,Yslot]
  by_cases h : a ≤ z.s
  · rw [min_eq_left h,pow_add (s t) (z.y+1),pow_succ]
    have eq := tail_high (s (d:=d) r) (s t) h
    linear_combination -u k ^ z.u * u b ^ z.v * s t ^ z.y * s t * eq
  · rw [min_eq_right (by omega),Nat.sub_eq_zero_of_le (by omega),add_zero,pow_succ,
      tail_low _ _ (by omega)]
    ring

#print axioms clipped_eval
#print axioms clipped_tail
end
end Harborth.Even47.Ordered
