import Even47Rows
import EvenStageDetector
import Even47Phi
namespace Harborth.Even47.Compare
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [Algebra F k] {a d : ℕ}

def orientation (D : B1 a d) (r : A a) : Tournament (A d) where
  adj b t := if b = t then 0 else D.R (.inl (r,b)) (.inl (r,t))
  irrefl _ := if_pos rfl
  complete b t h := by simp [h,Ne.symm h,Path.transpose_entry]

theorem response_row (D : B1 a d) (r : A a) (u : A d → k) (Q : k → k → k)
    (p q : ℕ) :
    EvenStage.response (orientation D r) u Q p q =
    row D u r (fun b t => u b ^ p * u t ^ q * ((u b + u t) * Q (u b) (u t))) := by
  unfold EvenStage.response row
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_erase_add _ _ (mem_univ b)]
  simp only [sub_self,mul_zero,zero_mul,add_zero]
  refine sum_congr rfl fun t ht => ?_
  have h := Ne.symm (mem_erase.mp ht).1
  have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases bits (D.R (.inl (r,b)) (.inl (r,t))) with e|e <;>
    simp [orientation,h,e,tourEntry,Path.entry,weight_eq,lagWt_eq_lagrangeWeight,
      CharTwo.sub_eq_add] <;> ring

theorem last (D : B1 a d) (hd : 2 ≤ d) {s : A a → k} (hs : Function.Injective s)
    {u : A d → k} (hu : AlgebraicIndependent F u)
    (B : ℕ → Rows k a d) (L : ℕ) (Q : A a → BivPoly k (d-1) (d-2))
    (fac : ∀ r b t, B L r b t = (u b + u t) * evalBiv (Q r) (u b) (u t))
    (hz : ∀ p < d, ∀ q < d, ∀ n < 2*a, Z D s u B n L p q = 0) :
    Q = 0 := by
  let φ : MvPolynomial (A d) F →+* k := (MvPolynomial.aeval u).toRingHom
  have hφ : Function.Injective φ := hu
  let ψ : GenField (2*d) F →+* k := IsFractionRing.lift hφ
  have node : ψ ∘ genNodes (2*d) F = u := by
    funext i
    unfold ψ genNodes
    rw [Function.comp_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X u i
  apply EvenStage.last_detector hd ψ (orientation D) s hs Q
  intro p hp q hq i hi j hj
  rw [node,← hz p hp q hq (i+j) (by omega)]
  unfold EvenStage.Z Z
  refine sum_congr rfl fun r _ => ?_
  simp only [response_row,fac,weight_eq,lagWt_eq_lagrangeWeight]
  ring

#print axioms last
end
end Harborth.Even47.Compare
