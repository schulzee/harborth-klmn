import ThreeOdd47Trace
import ThreeOdd47MixedBound

namespace Harborth.ThreeOdd47.Mixed
open Module Harborth.EvenStage.Positive.Filtration
open Harborth.TwoEven47 (drop_ker atNodes)
noncomputable section
variable {a h d j i : ℕ} {Z : Type} [Field Z] [CharP Z 2]
variable (φ : K a h →+* Z) (B : B1 a h (2*d+1)) (u : O d → Z)

def traceA (Z : Type) [Field Z] (a h j : ℕ) :=
  traceMap Z j (show a+1+h = a+h+1 by omega)
def traceB (Z : Type) [Field Z] (a h j : ℕ) :=
  traceMap Z j (show a+(h+1) = a+h+1 by omega)
def imageA (j i : ℕ) :=
  LinearMap.range ((atNodes u (traceA Z a h j)).domRestrict (space u (localA φ B j) i))
def imageB (j i : ℕ) :=
  LinearMap.range ((atNodes u (traceB Z a h j)).domRestrict (space u (localB φ B j) i))

theorem rest (hu : Function.Injective u) (hi : i ≤ 2*d+1) :
    dimA φ B u j i + dimB φ B u j i ≤
      (finrank Z ↥(imageA φ B u j i ⊔ imageB φ B u j i):ℤ) +
      finrank Z ↥(imageA φ B u j i ⊓ imageB φ B u j i) +
      (dimA φ B u (j+1) i + dimB φ B u (j+1) i) := by
  have ia : Function.Injective (shift Z (a+1) h (a+h+1) j) := shift_inj φ (by omega) (by omega)
  have ib : Function.Injective (shift Z a (h+1) (a+h+1) j) := shift_inj φ (by omega) (by omega)
  have a₁ := drop_ker hu hi (localA φ B j) (localA φ B (j+1))
    _ (traceA Z a h j) ia (division (by omega) ia) (fun _ _ z => shift_localA φ z)
  have b₁ := drop_ker hu hi (localB φ B j) (localB φ B (j+1))
    _ (traceB Z a h j) ib (division (by omega) ib) (fun _ _ z => shift_localB φ z)
  have a₂ := ((atNodes u (traceA Z a h j)).domRestrict (space u (localA φ B j) i)).finrank_range_add_finrank_ker
  have b₂ := ((atNodes u (traceB Z a h j)).domRestrict (space u (localB φ B j) i)).finrank_range_add_finrank_ker
  have e := Submodule.finrank_sup_add_finrank_inf_eq (imageA φ B u j i) (imageB φ B u j i)
  unfold imageA imageB at e ⊢
  unfold dimA dimB
  unfold D at a₁ b₁ ⊢
  zify at a₂ b₂ e
  linarith! only [a₂,b₂,e,a₁,b₁]

#print axioms rest
end
end Harborth.ThreeOdd47.Mixed
