import FourColumnInversionPoly
import FourColumnPack
namespace Harborth.BasePaper.Spoke.Four
open NoPole Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

def atPole (p : I a h) (u : K) : K[X] :=
  C u ^ expU p * (X*C u)^(a+1-hor p) * 0^col p

lemma atPole_zero (p : I a h) (u : K) :
    (atPole p u).eval 0 = if hor p = a+1 then u^expU p else 0 := by
  unfold atPole
  by_cases e : hor p = a+1
  · have c : col p = 0 := by unfold hor at e; omega
    simp [e,c]
  have z : a+1-hor p ≠ 0 := by unfold hor at *; omega
  simp [e,zero_pow z]

lemma atPole_inc [CharP (Fr K) 2] (p : I a h) (u : K) (hu : u ≠ 0) :
    inc K (atPole p u) = (δ K*cst K u)^(a+1) *
      scaledSlot p (cst K u) (δ K*cst K u)⁻¹ := by
  have ne : δ K*cst K u ≠ 0 := mul_ne_zero δ_ne ((map_ne_zero_iff _ (cst K).injective).mpr hu)
  have e : unitFactor (cst K u) (δ K*cst K u)⁻¹ = 0 := by
    rw [unitFactor,mul_inv_cancel₀ ne,CharTwo.add_self_eq_zero]
  rw [atPole,scaledSlot,e,map_mul,map_mul,map_pow,map_pow,map_pow,map_zero,map_mul]
  change (cst K u)^expU p * (δ K*cst K u)^(a+1-hor p) * 0^col p = _
  rw [pow_sub₀ _ ne (by unfold hor; omega),inv_pow]
  ring

theorem top_zero [CharP (Fr K) 2] (B : I a h → I a h → K[X]) (u v y : K)
    (hu : u ≠ 0)
    (hz : run B (cst K u) (δ K*cst K u)⁻¹ (cst K v) (cst K y) = 0) :
    (∑ p, ∑ q, if hor p = a+1 then low B p q * u^expU p * (v^expU q*y^hor q)
      else 0) = 0 := by
  have e : (∑ p, ∑ q, B p q * atPole p u * slotP q v y) = 0 := by
    apply inc_inj
    rw [map_zero,← mul_zero ((δ K*cst K u)^(a+1)),← hz]
    simp only [run,map_sum,map_mul,inc_slot,atPole_inc _ u hu,mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have e' := congrArg (Polynomial.eval 0) e
  simpa [low,eval_finsetSum,atPole_zero,slotP,mul_ite,ite_mul] using e'

end
end Harborth.BasePaper.Spoke.Four
