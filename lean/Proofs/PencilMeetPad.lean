import PencilMeetDefs

namespace Harborth.BasePaper.Witness
open Module
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {p q d u w w' : ℕ} (W : Witness K p q d u w)
    {ι : Type} [Fintype ι]

/-- Add dual equations on the unused coordinates of a padded witness. -/
def addTests (h : w ≤ w') (idx : ι → Fin w') (T : (AltIndex d → K) →ₗ[K] (ι → K)) :
    (AltIndex d → K) →ₗ[K] Dual K (Vec K w') where
  toFun f := {
    toFun x := padDual K h (W.XQ f) x + ∑ i, T f i * x (idx i)
    map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]; abel
    map_smul' := by
      intro c x
      simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intros; ring }
  map_add' := by
    intros; apply LinearMap.ext; intro x
    simp [add_mul,Finset.sum_add_distrib]; abel
  map_smul' := by
    intros; apply LinearMap.ext; intro x
    simp [mul_add,Finset.mul_sum,mul_assoc]

variable (h : w ≤ w') (idx : ι → Fin w') (hi : ∀ i, w ≤ (idx i).val)
    (T : (AltIndex d → K) →ₗ[K] (ι → K))

include hi in
lemma addTests_apply (f : AltIndex d → K) (x : Vec K w) :
    W.addTests h idx T f (padVec K h x) = W.XQ f x := by
  simp only [addTests,LinearMap.coe_mk,AddHom.coe_mk,pad_apply]
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [padVec,not_lt.mpr (hi i)]

include hi in
lemma tests_zero (f : AltIndex d → K) (hf : W.addTests h idx T f = 0) :
    W.XQ f = 0 := by
  apply LinearMap.ext; intro x
  rw [← W.addTests_apply h idx hi T f x,hf]; rfl

include hi in
lemma extra_zero (inj : Function.Injective idx) (f : AltIndex d → K)
    (hf : W.addTests h idx T f = 0) : T f = 0 := by
  have h0 := W.tests_zero h idx hi T f hf
  funext i
  classical
  have eq := LinearMap.congr_fun hf (Pi.single (idx i) 1)
  simpa [addTests,h0,Pi.single_apply,inj.eq_iff,mul_ite] using eq

def expand (hi : ∀ i, w ≤ (idx i).val) : Witness K p q d u w' where
  e := W.e
  X := W.X
  μ := W.μ
  evalInj := W.evalInj
  weights := W.weights
  dimQ := W.dimQ
  RP := W.RP
  XP := (padVec K h).comp W.XP
  uQ := W.uQ
  RQ := W.RQ
  XQ := W.addTests h idx T
  Y := W.Y
  balance := by intro x z; rw [LinearMap.comp_apply,W.addTests_apply h idx hi,W.balance]
  kernelP := (W.pad h).kernelP
  kernelQ := fun x hx hy => W.kernelQ x hx (W.tests_zero h idx hi T _ hy)
  star := W.star

#print axioms expand
#print axioms extra_zero
end
end Harborth.BasePaper.Witness
