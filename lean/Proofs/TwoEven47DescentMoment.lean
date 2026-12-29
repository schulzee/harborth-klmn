import TwoEven47DescentShape
import TwoEven47DerivativeDiag
import TwoEven47DescentDiag
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem Next.moment (H : Next G T J) {e g h y : ℕ}
    (he : e ≤ a) (hg : g < a) (hh : h ≤ b) (hy : y < b) :
    M G (((mono e 0 g 0 + mono g 0 e 0) * (mono 0 h 0 y + mono 0 y 0 h)) * J) = 0 := by
  let f : Poly a b := (mono e 0 g 0 + mono g 0 e 0) * (mono 0 h 0 y + mono 0 y 0 h)
  have k : f ∈ span a b (fun x y s t => x ≤ a ∧ y ≤ b ∧ s ≤ a ∧ t ≤ b) := by
    simp only [f,add_mul,mul_add,mono_mul]
    repeat' first | apply Submodule.add_mem | apply mono_mem | omega
  have z : wz * quot f = f := by
    have l : low f = 0 := by
      have X : px (a-1) f = 0 := by
        simp only [f,add_mul,mul_add,mono_mul,px,map_add,onMono_apply,zero_add,add_zero,
          add_comm g e,CharTwo.add_self_eq_zero]
      have Y : py (b-1) f = 0 := by
        simp only [f,add_mul,mul_add,mono_mul,py,map_add,onMono_apply,zero_add,add_zero,
          add_comm y h,CharTwo.add_self_eq_zero]
      rw [low,X,Y,map_zero,zero_add,zero_add]
    rw [quot_eq,l,add_zero]
  have q : quot f ∈ span a b (ordinary a b 0) := by
    rw [← z] at k
    refine span_iff.mpr fun m hm => ?_
    simp only [ordinary,add_zero]
    exact ⟨quotient_bound k m hm 0 a (fun _ w => w.1),
      quotient_bound k m hm 1 b (fun _ w => w.2.1),
      quotient_bound k m hm 2 a (fun _ w => w.2.2.1),
      quotient_bound k m hm 3 b (fun _ w => w.2.2.2)⟩
  have t := H.van 0 _ q
  rw [mul_right_comm,z] at t
  have r := free_target G (span_mul k H.rest (by intros;omega))
  rw [mul_add,map_add,t,add_zero] at r
  exact r

theorem Next.diagonal (H : Next G T J) (q : A b) (p : A a) :
    tab J q p q p = 0 := by
  have v (n : A a) (m : A b) := derivative_diag H.equation
    (min a n.val) (min_le_left _ _) (n.val-a) (by omega)
    (min b m.val) (min_le_left _ _) (m.val-b) (by omega)
  have z : (fun r => weight s r ^ 2 * tab J q r q r) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero Ordered.s_injective
    intro n
    have w : (fun i => weight u i ^ 2 * ∑ r, weight s r ^ 2 * tab J i r i r * s r ^ n.val) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero Ordered.u_injective
      intro m
      have k := v n m
      rw [H.moment (min_le_left _ _) (by omega) (min_le_left _ _) (by omega),
        show min a n.val + (n.val-a) = n.val by omega,
        show min b m.val + (m.val-b) = m.val by omega,sum_comm] at k
      refine Eq.trans ?_ k
      apply sum_congr rfl; intro i _
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl; intro r _
      ring
    exact (mul_eq_zero.mp (congrFun w q)).resolve_left (pow_ne_zero 2
      (Ordered.weight_nonzero Ordered.u_injective q))
  exact (mul_eq_zero.mp (congrFun z p)).resolve_left (pow_ne_zero 2
    (Ordered.weight_nonzero Ordered.s_injective p))

theorem Next.alt (H : Next G T J) (ha : 2 ≤ a) (hb : 2 ≤ b) : diag J = 0 :=
  diag_of_grid ha hb (span_mono (by unfold slim;intros;omega) H.bounds) H.diagonal

#print axioms Next.alt
