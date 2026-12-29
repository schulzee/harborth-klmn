import PencilWitness

namespace Harborth.BasePaper.Witness
open Module
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {p q d u w w' : ℕ} (W : Witness K p q d u w)

def padVec (K : Type) [Field K] (_h : w ≤ w') : Vec K w →ₗ[K] Vec K w' where
  toFun x i := if h' : i.val < w then x ⟨i.val,h'⟩ else 0
  map_add' := by intros; funext i; by_cases hi : i.val < w <;> simp [hi]
  map_smul' := by intros; funext; simp

def padDual (K : Type) [Field K] (h : w ≤ w') :
    Dual K (Vec K w) →ₗ[K] Dual K (Vec K w') where
  toFun f := f.comp (LinearMap.funLeft K K (Fin.castLE h))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [CharP K 2] in
lemma pad_apply (h : w ≤ w') (f : Dual K (Vec K w)) (x : Vec K w) :
    padDual K h f (padVec K h x) = f x := by
  change f (fun i => if h' : i.val < w then x ⟨i.val,h'⟩ else 0) = _
  simp

/-- Odd independent crossings form a subset of the drawing's crossings.
Zero coordinates allow the witness to use the original count. -/
def pad (h : w ≤ w') : Witness K p q d u w' where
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
  XQ := (padDual K h).comp W.XQ
  Y := W.Y
  balance := by intro x t; rw [W.balance,LinearMap.comp_apply,LinearMap.comp_apply,pad_apply]
  kernelP := by
    intro x hx hy
    apply W.kernelP x hx
    funext i
    have h' := congrFun hy (Fin.castLE h i)
    simpa [padVec] using h'
  kernelQ := by
    intro x hx hy
    apply W.kernelQ x hx
    apply LinearMap.ext; intro y
    rw [← pad_apply h (W.XQ x) y]
    exact LinearMap.congr_fun hy _
  star := W.star

lemma diag_pad (h : w ≤ w') : (W.pad h).diag = W.diag := by
  have e : LinearMap.ker (W.pad h).B = LinearMap.ker W.B := by
    ext z
    simp only [LinearMap.mem_ker]
    constructor
    · intro hz
      obtain ⟨hy,hx⟩ := (W.pad h).bzero hz
      change W.Y z = 0 at hy
      change padDual K h (W.XQ (symmMap K d z)) = 0 at hx
      have hz' : W.XQ (symmMap K d z) = 0 := by
        apply LinearMap.ext; intro y
        rw [← pad_apply h _ y,hx]; rfl
      apply LinearMap.ext; intro y
      simp [B,hy,hz']
    · intro hz
      obtain ⟨hy,hx⟩ := W.bzero hz
      apply LinearMap.ext; intro y
      simp [B,pad,hy,hx]
  unfold diag
  rw [e]
  rfl

#print axioms pad
#print axioms diag_pad
end
end Harborth.BasePaper.Witness
