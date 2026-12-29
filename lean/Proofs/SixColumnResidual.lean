import SixColumnBoundary
namespace Harborth.SixColumn
open Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {n : ℕ} {H V C P R : Grid n K}

def rectangle (K : Type) [Field K] (r b : Fin n) (i : Fin 6) : EdgeVec K n 6 :=
  unit r i - unit r 0 - (unit b i - unit b 0)

lemma rect_cyclic (r b : Fin n) (i : Fin 6) : cyclic (rectangle K r b i) := by
  constructor <;> intro x <;> simp [rectangle,unit,ite_and,Finset.sum_sub_distrib,
    Finset.sum_ite_irrel]

lemma rect_eval (R : Grid n K) (r b t : Fin n) (i j : Fin 6) :
    bil (perm R) (rectangle K r b i) (unit t j) =
    R r t i j - R r t 0 j - (R b t i j - R b t 0 j) := by
  rw [← bil_flip R,unit_bil]
  simp [perm,flip,rectangle,unit,ite_and,mul_ite,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_ite_irrel]

lemma Compatible.rem (h : Compatible C P) (b : Fin n) (ev : P = H+V)
    (hv : Vert V) : Remainder C H := by
  let R := C - (P + flip P)
  have z (A B) (cy : cyclic A ∨ cyclic B) : bil (perm R) A B = 0 := by
    have e : bil (perm R) A B =
        bil (perm C) A B - (bil (perm P) A B + bil (perm (flip P)) A B) := by
      simp [bil,perm,R,sub_mul,add_mul,mul_add,mul_sub,Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    rw [e,bil_flip,h A B cy,sub_self]
  have e (r t i j) : R r t i j - R r t 0 j - (R b t i j - R b t 0 j) = 0 := by
    rw [← rect_eval]; exact z _ _ (.inl (rect_cyclic _ _ _))
  have f (r t i j) : R r t i j - R r t i 0 - (R r b i j - R r b i 0) = 0 := by
    change flip R t r j i - flip R t r 0 i - (flip R b r j i - flip R b r 0 i) = 0
    rw [← rect_eval,bil_flip]; exact z _ _ (.inr (rect_cyclic _ _ _))
  refine ⟨fun r t _ _ => R r t 0 0,
    fun r t i j => V r t i j + (R b t i j - R b t 0 j),
    fun t r j i => V t r j i + (R r b 0 j - R r b 0 0),fun _ _ _ _ => rfl,
    fun r r' t i j => by dsimp only; rw [hv r r' t i j],fun r r' t i j => by dsimp only; rw [hv r r' t i j],?_⟩
  funext r t i j
  have g := sub_eq_zero.mp (e r t i j)
  have k := sub_eq_zero.mp (f r t 0 j)
  have eq : C r t i j = R r t i j + (P r t i j + P t r j i) := (sub_add_cancel _ _).symm
  rw [eq,ev]
  simp only [Pi.add_apply,flip]
  rw [← g,← k]
  ring
end
end Harborth.SixColumn
