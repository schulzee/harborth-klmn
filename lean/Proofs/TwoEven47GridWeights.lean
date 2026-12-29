import TwoEven47GridReduced
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

theorem redA (p : A a) : Red (labA (a:=a) (d:=d) (.inl p)) 0 := by
  simpa only [labA,Sum.elim_inl,emb,zero_mul] using eps_red.mul (Red.const (s (d:=d) p))

theorem redB (q : A d) : Red (labA (a:=a) (d:=d) (.inr q)) (u q)⁻¹ :=
  (Red.const _).inv (u_ne _)

theorem leadA (p : A a) : Red (eps (K a d) ^ (2*a-1) * weight (labA (a:=a) (d:=d)) (.inl p))
    (weight s p * uProd a d) := by
  have eq : weight (labA (a:=a) (d:=d)) (.inl p) =
      (∏ r ∈ univ.erase p, (labA (a:=a) (d:=d) (.inl p) + labA (.inl r))⁻¹) *
      ∏ i : A d, (labA (.inl p) + labA (.inr i))⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp
  rw [eq,← mul_assoc,show eps (K a d) ^ (2*a-1) =
    ∏ _ ∈ univ.erase p, eps (K a d) by simp [A],← prod_mul_distrib]
  apply Red.mul
  · apply Red.prod
    intro r hr
    simp only [labA,Sum.elim_inl,← mul_add,mul_inv,← mul_assoc]
    rw [mul_inv_cancel₀ (tau_ne _),one_mul]
    apply ((Red.const _).add (Red.const _)).inv
    rw [Ne,CharTwo.add_eq_zero]
    exact fun e => (mem_erase.mp hr).1 (s_injective e.symm)
  · apply Red.prod
    intro i _
    simpa using ((redA (d:=d) p).add (redB (a:=a) i)).inv (by simpa using u_ne (a:=a) i)

theorem leadB (i : A d) : Red (weight (labA (a:=a) (d:=d)) (.inr i))
    (weight u i * (u i)^(2*(a+d)-2) * uProd a d) := by
  have eq : weight (labA (a:=a) (d:=d)) (.inr i) =
      (∏ p : A a, (labA (a:=a) (d:=d) (.inr i) + labA (.inl p))⁻¹) *
      ∏ q ∈ univ.erase i, (labA (.inr i) + labA (.inr q))⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp
  rw [eq,← reciprocal_weight]
  apply Red.mul
  · apply Red.prod
    intro p _
    exact ((redB i).add (redA p)).inv (by simp [u_ne])
  · apply Red.prod
    intro q hq
    apply ((redB _).add (redB _)).inv
    rw [Ne,CharTwo.add_eq_zero,_root_.inv_inj]
    exact fun e => (mem_erase.mp hq).1 (u_injective e.symm)

#print axioms leadA
#print axioms leadB
end
end Harborth.TwoEven47.Special
