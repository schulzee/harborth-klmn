import Even47ColumnDeriv
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J : Slot a d} {ha : 0 < a}

def moment (i : A d) (e l : ℕ) : Slot a d →ₗ[K a d] K a d where
  toFun f := ∑ p, ∑ r, weight s p * weight s r * s p ^ e * s r ^ l * f i p i r
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem moment_eval (i : A d) (e l : ℕ) :
    moment i e l J = ∑ p, ∑ r, weight s p * weight s r * s p ^ e * s r ^ l * J i p i r := by
  rfl

theorem moment_zero (h : J ∈ W D ha) (i : A d) {e l : ℕ} (he : e ≤ a) (hl : l < a) :
    moment i e l J = 0 := by
  have t := safe_W h
  clear h
  induction t using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,hm,rfl⟩ := hx
    have hz := double_power (s_injective (a:=a) (d:=d)) (s_injective (a:=a) (d:=d))
      (b:=e+m.s) (c:=l+m.y) (by rw [Fintype.card_fin]; unfold safe at hm; omega)
    rw [moment_eval,← mul_zero (u (a:=a) i ^ m.u * u i ^ m.v),← hz]
    simp only [sum_mul]
    simp only [mul_sum,mono,pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | zero => rw [map_zero]
  | add _ _ _ _ x y => rw [map_add,x,y,add_zero]
  | smul c _ _ x => rw [map_smul,x,smul_zero]

theorem diag_vanish (aa : 2 ≤ a) (dd : 2 ≤ d) (h : J ∈ W D ha) (sym : rev J = J)
    (hv : Vanish D J) (i : A d) (p : A a) : J i p i p = 0 := by
  have z : (fun r => weight s r ^ 2 * J i r i r) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero s_injective
    intro n
    let e := min a n.val
    let l := n.val-a
    have he : e ≤ a := min_le_left _ _
    have hl : l < a := by unfold l; omega
    have m := moment_zero h i he hl
    rw [moment_eval] at m
    have o := off_moments i (cost_zero aa dd h sym hv i) he hl
    conv at m =>
      lhs; arg 2; ext r
      rw [← sum_erase_add _ _ (mem_univ r)]
    rw [sum_add_distrib,o,zero_add] at m
    refine Eq.trans ?_ m
    apply sum_congr rfl
    intro r _
    rw [show n.val = e+l by unfold e l; omega,pow_add]
    ring
  exact (mul_eq_zero.mp (congrFun z p)).resolve_left (pow_ne_zero 2 (weight_nonzero s_injective p))

#print axioms diag_vanish
end
end Harborth.Even47.Ordered
