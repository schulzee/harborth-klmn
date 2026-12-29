import Even47KeysSeries
namespace Harborth.Even47.Ordered
open Harborth.EvenStage Harborth.Paper2 Finset Harborth.Even47.Path
noncomputable section
variable {a d p q : ℕ}
set_option maxHeartbeats 1200000

theorem Tower.unique {J : Slot a d} {U V : ℕ → Slot a d}
    (h : Tower J U) (g : Tower J V) : U = V := by
  funext m
  induction m with
  | zero => rw [h.start,g.start]
  | succ m ih =>
    have eq : zSlot a d * U (m+1) = zSlot a d * V (m+1) := by
      suffices zSlot a d * U (m+1) + remainder (V m) = zSlot a d * V (m+1) + remainder (V m) from add_right_cancel this
      calc
        _ = U m := by simpa only [ih] using (h.div m).symm
        _ = V m := ih
        _ = _ := g.div m
    funext i r q t
    have off (b : A d) (hb : b ≠ q) : U (m+1) b r q t = V (m+1) b r q t := by
      have hn : u (a:=a) b + u q ≠ 0 := by rw [Ne,CharTwo.add_eq_zero,u_injective.eq_iff]; exact hb
      exact mul_left_cancel₀ hn (congrFun (congrFun (congrFun (congrFun eq b) r) q) t)
    by_cases hi : i ≠ q
    · exact off i hi
    have z := short_free _ (Submodule.sub_mem _ (h.cap (m+1)) (g.cap (m+1))) r t q
    simp only [Pi.sub_apply] at z
    rw [sum_eq_single_of_mem q (mem_univ q)] at z
    · have hn : weight (u (a:=a)) q ≠ 0 := by
        rw [weight_eq]; exact lagWt_ne_zero u_injective q
      rw [not_ne_iff.mp hi]
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hn)
    · intro b _ hb; rw [off b hb,sub_self,mul_zero]

variable (S : Finset Powers) (f : Powers → K a d)

def partValue (m p q : ℕ) (r : A a) (i : A d) (t : A a) :=
  ∑ z ∈ S, f z * s r ^ z.s * s t ^ z.y *
    Compare.part (Compare.free u (u i)) m (z.u+p) (z.v+q)

theorem shift_eval (D : B1 a d) (m e l : ℕ) (hp : p+2 ≤ 2*d) (hq : q+2 ≤ 2*d) :
    HH D (parts S f m * (mono ⟨p,e,q,l⟩ + mono ⟨q,e,p,l⟩)) =
      Limits.horizontal D (fun r i t => s r ^ e * s t ^ l *
        Compare.shiftedResponse S (fun z => f z * s r ^ z.s * s t ^ z.y)
          (fun _ => Compare.free u (u i)) Powers.u Powers.v m p q) := by
  unfold HH
  apply congrArg
  funext r i t
  conv_rhs => simp only [Compare.shiftedResponse,mul_add,sum_add_distrib]
  rw [← parts_moment S f m p q hp,← parts_moment S f m q p hq]
  simp only [Pi.mul_apply,Pi.add_apply,mono,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro k _
  ring

theorem product_eval (D : B1 a d) (m : ℕ) {V : Slot a d}
    (T : Finset Powers) (g : Powers → K a d) (hT : ∀ z ∈ T, colCap d z)
    (rep : V = ∑ z ∈ T, g z • mono z) :
    HH D (Yslot a d * V * parts S f m) = Limits.horizontal D (fun r i t =>
      s t * ∑ z ∈ T, g z * s r ^ z.s * s t ^ z.y * partValue S f m z.u z.v r i t) := by
  unfold HH
  apply congrArg
  funext r i t
  simp only [rep,Pi.mul_apply,Yslot,Finset.sum_apply,Pi.smul_apply,mono,smul_eq_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro z hz
  have h := hT z hz
  unfold colCap at h
  rw [partValue,← parts_moment S f m z.u z.v (by omega)]
  simp only [mul_sum]
  apply sum_congr rfl; intro k _
  ring

#print axioms Tower.unique
#print axioms shift_eval
#print axioms product_eval
end
end Harborth.Even47.Ordered
