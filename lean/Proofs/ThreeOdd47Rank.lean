import ThreeOdd47Grid

/-! Ordered evaluation in #266 (3). Removing just the first component of the
exceptional pairing restores isotropy. Keep the kernel in the bound. -/
namespace Harborth.ThreeOdd47
open Finset Module LinearMap Harborth.Paper1
open Harborth.Even47 (weight)
open Harborth.Even47.Ordered (weight_nonzero)
noncomputable section
variable {a h n : ℕ}

abbrev Poly (a h : ℕ) := MvPolynomial (Fin 4) (K a h)
abbrev Values (B : B1 a h n) := (↥(crossings B) → K a h) × (↥(crossings B) → K a h)

def atPair (p q : Grid a h) : Poly a h →ₗ[K a h] K a h :=
  (MvPolynomial.aeval ![x p.1, y p.2, x q.1, y q.2]).toLinearMap

variable (B : B1 a h n)
def ordered : Poly a h →ₗ[K a h] Values B :=
  (LinearMap.pi fun z : ↥(crossings B) => atPair z.val.1 z.val.2).prod
    (LinearMap.pi fun z : ↥(crossings B) => atPair z.val.2 z.val.1)

def scale (z : Grid a h × Grid a h) : K a h :=
  weight x z.1.1 * weight x z.2.1 * weight y z.1.2 * weight y z.2.2 *
    (x z.1.1 + x z.2.1) * (y z.1.2 + y z.2.2)

theorem scale_nonzero (z : ↥(crossings B)) : scale z.val ≠ 0 := by
  obtain ⟨r,g,_⟩ := (mem_filter.mp z.property).2
  unfold scale
  simp only [ne_eq,mul_eq_zero,weight_nonzero xin,weight_nonzero yin,CharTwo.add_eq_zero,
    xin.eq_iff,yin.eq_iff,ne_of_lt r,g,false_or,not_false_eq_true]

def pairing : Values B →ₗ[K a h] Values B →ₗ[K a h] K a h :=
  LinearMap.mk₂ _ (fun f g => ∑ z : ↥(crossings B), scale z.val * (f.1 z * g.2 z + f.2 z * g.1 z))
    (by intros; simp [add_mul,mul_add,sum_add_distrib]; ring)
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib]; ring)
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)

theorem nondegenerate (f : Values B) (hf : ∀ g, pairing B f g = 0) : f = 0 := by
  classical
  apply Prod.ext
  · funext z
    simpa [pairing,Pi.single_apply,scale_nonzero B] using hf (0,Pi.single z 1)
  · funext z
    simpa [pairing,Pi.single_apply,scale_nonzero B] using hf (Pi.single z 1,0)

variable {W : Type} [AddCommGroup W] [Module (K a h) W] [FiniteDimensional (K a h) W]
variable (E : W →ₗ[K a h] Values B)
variable {U : Type} [AddCommGroup U] [Module (K a h) U]
variable (P : W →ₗ[K a h] U) (L : U →ₗ[K a h] W →ₗ[K a h] K a h)


def residual : Prop := ∀ f g : W, pairing B (E f) (E g) = L (P f) g + L (P g) f

theorem rank_defect (iso : residual B E P L) :
    finrank (K a h) W ≤ (crossings B).card + finrank (K a h) (ker (E)) +
      finrank (K a h) (LinearMap.range P) := by
  let e := (E).comp (ker P).subtype
  have bound := finrank_isotropic_le (pairing B) (nondegenerate B) (LinearMap.range e) (by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    change pairing B (E f.val) (E g.val) = 0
    simp [iso f.val g.val,mem_ker.mp f.property,mem_ker.mp g.property])
  rw [finrank_prod,finrank_pi,Fintype.card_coe] at bound
  let i : ker e →ₗ[K a h] ker (E) :=
    ((ker P).subtype.comp (ker e).subtype).codRestrict _ fun f => f.property
  have hi : Function.Injective i := fun _ _ eq =>
    Subtype.ext (Subtype.ext (congrArg (fun z : ker E => (z.val : W)) eq))
  have m := LinearMap.finrank_le_finrank_of_injective hi
  have k₁ := e.finrank_range_add_finrank_ker
  have k₂ := P.finrank_range_add_finrank_ker
  omega

#print axioms rank_defect
end
end Harborth.ThreeOdd47
