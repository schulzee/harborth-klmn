import Even47LowCompare
import Even47KeysZero
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {p q α β j m : ℕ} {U : ℕ → Slot a d}

def testPair (D : B1 a d) (J : Slot a d) (p q α β : ℕ) :=
  hmon D J p α q β + hmon D J q α p β

theorem low_compare (g : Ready D ha i J) (tw : Tower J U) (pr : Prior D J U j)
    (hp : p ≤ d) (hq : q < d) (he : α < a) (hl : β < a) (hm : m < j) :
    Compare.Z D s u (slices U) (α+β) m p q = testPair D (U m) p q α β := by
  cases m with
  | succ m =>
    rw [pr.2 _ (by omega) hm _ _ _ _ hp hq he hl.le,hh_split];rfl
  | zero =>
    rw [pr.1 _ _ _ _ hp hq he.le hl.le (by omega),tw.start,mul_add,map_add]
    apply CharTwo.add_eq_zero.mp
    unfold testPair
    rw [add_add_add_comm]
    change gap D J p q α β + gap D J q p α β = 0
    rw [gap_sym g hp hq.le he hl,CharTwo.add_self_eq_zero]

theorem hmon_rec_wide (D : B1 a d) (tw : Tower J U) (m p e g h : ℕ) (hp : p+2 ≤ 2*d) :
    hmon D (U m) p e g h =
      hmon D (U (m+1)) (p+1) e g h + hmon D (U (m+1)) p e (g+1) h := by
  have eq : U m * mono ⟨p,e,g,h⟩ =
      U (m+1) * (mono ⟨p+1,e,g,h⟩ + mono ⟨p,e,g+1,h⟩) + remainder (U m) * mono ⟨p,e,g,h⟩ := by
    conv_lhs => rw [tw.div m]
    funext k r b t
    simp only [Pi.mul_apply,Pi.add_apply,mono,zSlot,pow_succ]; ring
  unfold hmon
  rw [eq,← hh_split]
  unfold HH
  apply congrArg; funext r b t
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  apply add_eq_left.mpr
  rw [← mul_zero (U m b r b t * s r ^ e * u b ^ g * s t ^ h),
    ← free (u_injective (a:=a) (d:=d)) (m:=p) (by omega),mul_sum]
  apply sum_congr rfl; intro k _
  simp only [Pi.mul_apply,remainder,mono]; ring

theorem test_rec (D : B1 a d) (tw : Tower J U) (hp : p+2 ≤ 2*d) (hq : q+2 ≤ 2*d) :
    testPair D (U (m+1)) (p+1) q α β + testPair D (U (m+1)) p (q+1) α β =
    testPair D (U m) p q α β := by
  unfold testPair
  rw [hmon_rec_wide D tw m p α q β hp,hmon_rec_wide D tw m q α p β hq]
  abel

#print axioms low_compare
#print axioms test_rec
end
end Harborth.Even47.Ordered
