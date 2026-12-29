import PencilProbe

namespace Harborth.BasePaper.Pencil
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c A B C : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def powers (p : ℕ) (x : K) := fun i : Fin p => x ^ i.val
def value {p : ℕ} (z : Tensor K p) (x y : K) := pairing z (powers p x) (powers p y)
def lambda (c C : ℕ) (v : V l m n) (e : Edge l m n) :=
  μ L e * rho L c v e * rho L C v e

def starBilin (c C p q : ℕ) (v : V l m n) (z : Tensor K q) (f : AltIndex p → K) :=
  ∑ e, ∑ d, if ordered D v e d then
    lambda L c C v e * lambda L c C v d *
      value (hollow K p f) (arg L v e) (arg L v d) * value z (arg L v d) (arg L v e)
    else 0

lemma rho_ne (c : ℕ) (v : V l m n) (e) : rho L c v e ≠ 0 := by
  rcases v with _|(_|k)
  · exact one_ne_zero
  · exact one_ne_zero
  apply pow_ne_zero
  rcases e with ⟨i,j⟩ | (⟨j,t⟩ | ⟨t,i⟩)
  · exact L.nt j
  · exact L.nt j
  · exact div_ne_zero (L.ns i) (L.nw t)

lemma vec_pair (v : V l m n) (z : Tensor K (cap a b c v)) (e d) :
    pairing z (localVec L a b c v e) (localVec L a b c v d) =
      rho L c v e * rho L c v d * value z (arg L v e) (arg L v d) := by
  simp only [value,pairing,localVec,powers,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma restrict_pair (v : V l m n) (z : Tensor K (h A B C)) {e d}
    (he : incident v e) (hd : incident v d) :
    pairing z (row L A B C e) (row L A B C d) =
      rho L C v e * rho L C v d *
        value (push (restrict L A B C v) z) (arg L v e) (arg L v d) := by
  rw [← vec_pair L (a:=A) (b:=B),push_eq,normalized L _ _ _ _ _ he,normalized L _ _ _ _ _ hd]

lemma diag_eval (A B C : ℕ) (z : Tensor K (h A B C)) (i) :
    weighted (Xmat L A B C) (weight L) z i =
      μ L (edgeIdx l m n i) * pairing z (row L A B C (edgeIdx l m n i))
        (row L A B C (edgeIdx l m n i)) := by
  simp only [weighted,Xmat,weight,Function.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.of_apply,pairing,row]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable [CharP K 2]

theorem star_test (v : V l m n) (z : Tensor K (h A B C))
    (hy : Ymap L D a b c A B C z = 0) (f : AltIndex (cap a b c v) → K) :
    starBilin L D c C _ _ v (push (restrict L A B C v) z) f = 0 := by
  rw [← probe L D v z hy f]
  unfold starBilin test
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  split
  · rename_i h
    rw [vec_pair L (a:=a) (b:=b) (c:=c),restrict_pair L v z h.2.1 h.1]
    unfold lambda; ring
  · rfl

#print axioms star_test
end
end Harborth.BasePaper.Pencil
