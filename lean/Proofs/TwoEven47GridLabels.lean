import ThreeOdd47LiftMatrix
import Even47StripTest
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

abbrev Ext (a d : ℕ) := Fr (K a d)
abbrev emb (a d : ℕ) : K a d →+* Ext a d := algebraMap _ _

def labA : T a d → Ext a d :=
  Sum.elim (fun p => eps (K a d) * emb a d (s p)) (fun q => (emb a d (u q))⁻¹)
def labB : T a d → Ext a d :=
  Sum.elim (fun p => (emb a d (s p))⁻¹) (fun q => eps (K a d) * emb a d (u q))

theorem s_ne (p : A a) : s (d:=d) p ≠ 0 := (independent_nodes a d).ne_zero _

theorem injA : Function.Injective (labA (a:=a) (d:=d)) := by
  rintro (p|q) (r|t) h
  · exact congrArg Sum.inl (s_injective ((emb a d).injective (mul_left_cancel₀ (tau_ne _) h)))
  · exact (apart_eps (u_ne t) h).elim
  · exact (apart_eps (u_ne q) h.symm).elim
  exact congrArg Sum.inr (u_injective ((emb a d).injective (inv_injective h)))

theorem injB : Function.Injective (labB (a:=a) (d:=d)) := by
  rintro (p|q) (r|t) h
  · exact congrArg Sum.inl (s_injective ((emb a d).injective (inv_injective h)))
  · exact (apart_eps (s_ne p) h.symm).elim
  · exact (apart_eps (s_ne r) h).elim
  exact congrArg Sum.inr (u_injective ((emb a d).injective (mul_left_cancel₀ (tau_ne _) h)))

abbrev Ring (a d : ℕ) := MvPolynomial (T a d ⊕ T a d) F
abbrev inclusion (a d : ℕ) : Ring a d →+* K a d := algebraMap _ _
theorem inject (a d : ℕ) : Function.Injective (inclusion a d) := IsFractionRing.injective _ _
variable (z : T a d → Ext a d)
def hom : Ring a d →+* Ext a d :=
  (MvPolynomial.aeval (R:=F) (Sum.elim (fun i => emb a d (node (.inl i))) z)).toRingHom

theorem goodNode (p : T a d ⊕ T a d) :
    Good (inclusion a d) (hom z) (node p) (Sum.elim (fun i => emb a d (node (.inl i))) z p) := by
  have h := Good.image (inclusion a d) (hom z) (MvPolynomial.X p)
  unfold hom at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h

#print axioms injA
#print axioms injB
#print axioms goodNode
end
end Harborth.TwoEven47.Special
