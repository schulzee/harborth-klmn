import Even47Domain
import SingleGridBarrier
namespace Harborth.Even47.Ordered
open Finset Module LinearMap Harborth.Paper1
noncomputable section
variable {a d : ℕ} {k I : Type} [Field k] [Fintype I]

abbrev Pair (a d : ℕ) := (A a × A d) × (A a × A d)
def crossings (D : B1 a d) := univ.filter fun z : Pair a d =>
  z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2 ∧ D.R (.inl z.1) (.inl z.2) = 1

def scale (z : Pair a d) : K a d :=
  weight s z.1.1 * weight s z.2.1 * weight u z.1.2 * weight u z.2.2 *
    (s z.1.1 + s z.2.1) * (u z.1.2 + u z.2.2)

theorem weight_nonzero [CharP k 2] [DecidableEq I] {x : I → k}
    (hx : Function.Injective x) (i : I) : weight x i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  apply inv_ne_zero
  rw [Ne,CharTwo.add_eq_zero]
  exact fun e => (mem_erase.mp hj).1 (hx e).symm

theorem scale_nonzero (D : B1 a d) (z : ↥(crossings D)) : scale z.val ≠ 0 := by
  obtain ⟨h,g,_⟩ := (mem_filter.mp z.property).2
  have hs : Function.Injective (s (a:=a) (d:=d)) := fun _ _ e =>
    Sum.inl.inj (Sum.inl.inj ((independent_nodes a d).injective e))
  have hu : Function.Injective (u (a:=a) (d:=d)) := fun _ _ e =>
    Sum.inr.inj (Sum.inl.inj ((independent_nodes a d).injective e))
  unfold scale
  simp only [ne_eq,mul_eq_zero,weight_nonzero hs,weight_nonzero hu,CharTwo.add_eq_zero,
    hs.eq_iff,hu.eq_iff,ne_of_lt h,g,false_or,not_false_eq_true]

abbrev Values (D : B1 a d) := (↥(crossings D) → K a d) × (↥(crossings D) → K a d)
def pairing (D : B1 a d) : Values D →ₗ[K a d] Values D →ₗ[K a d] K a d :=
  LinearMap.mk₂ _ (fun f g => ∑ z : ↥(crossings D), scale z.val * (f.1 z * g.2 z + f.2 z * g.1 z))
    (by intros; simp [add_mul,mul_add,sum_add_distrib]; ring)
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib]; ring)
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)

theorem nondegenerate (D : B1 a d) (f : Values D) (h : ∀ g, pairing D f g = 0) : f = 0 := by
  classical
  apply Prod.ext
  · funext z
    simpa [pairing,Pi.single_apply,scale_nonzero D] using h (0,Pi.single z 1)
  · funext z
    simpa [pairing,Pi.single_apply,scale_nonzero D] using h (Pi.single z 1,0)

theorem rank_bound (D : B1 a d) (e : Domain D →ₗ[K a d] Values D)
    (iso : ∀ f g, pairing D (e f) (e g) = 0) :
    finrank (K a d) (range e) ≤ gridCount D := by
  have h := finrank_isotropic_le (pairing D) (nondegenerate D) (range e)
    (by rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩; exact iso f g)
  rw [finrank_prod,finrank_pi,Fintype.card_coe,← two_mul] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

#print axioms rank_bound
end
end Harborth.Even47.Ordered
