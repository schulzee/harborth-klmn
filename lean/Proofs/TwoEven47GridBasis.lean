import TwoEven47GridMask
import Even47KeysBasis
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

set_option maxHeartbeats 800000
open Module

/- Recovery for every exponent in the full subcritical rectangle. -/
open Classical in
theorem decode_full (e f : Powers) (hf : f.u < 2*d ∧ f.v < 2*d ∧ f.s < 2*a ∧ f.y < 2*a) :
    decode a d e (mono f) = if e = f then 1 else 0 := by
  have eq : decode a d e (mono f) =
      (∑ i, recover (u (a:=a) (d:=d)) e.u i * u i ^ f.u) *
      (∑ p, recover (s (a:=a) (d:=d)) e.s p * s p ^ f.s) *
      (∑ q, recover (u (a:=a) (d:=d)) e.v q * u q ^ f.v) *
      (∑ r, recover (s (a:=a) (d:=d)) e.y r * s r ^ f.y) := by
    rw [mul_assoc (_ : K a d) (_ : K a d) (∑ r, recover (s (a:=a) (d:=d)) e.y r * s r ^ f.y),mul_assoc]
    simp only [decode,LinearMap.coe_mk,AddHom.coe_mk,mono,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq,recover_power u_injective _ (by omega),recover_power s_injective _ (by omega),
    recover_power u_injective _ (by omega),recover_power s_injective _ (by omega)]
  cases e; cases f
  simp [Powers.mk.injEq,mul_ite]
  split_ifs <;> simp_all

theorem independent {I : Type} [Fintype I] (e : I → Powers)
    (he : Function.Injective e) (g : ∀ i, support a d (e i)) :
    LinearIndependent (K a d) (fun i => (mono (e i) : Slot a d)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have t := congrArg (decode a d (e i)) h
  rw [map_zero,map_sum,sum_eq_single i] at t
  · rw [map_smul,decode_full _ _ (by have := g i; unfold support at this; omega),
      if_pos rfl,smul_eq_mul,mul_one] at t
    exact t
  · intro j _ ne
    rw [map_smul,decode_full _ _ (by have := g j; unfold support at this; omega),
      if_neg (fun eq => ne (he eq.symm)),smul_zero]
  · simp

#print axioms independent
end
end Harborth.TwoEven47.Grid
