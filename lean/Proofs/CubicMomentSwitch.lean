import CubicMomentPath
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K]

variable [CharP K 2] (D : EvenStage.Data K 11 8) (T : Fin 11 → Tournament (Fin 8))
    (η : Fin 11 → Fin 8 → Bool) (C : Coeff K 5 4 3)
    (Q : Fin 11 → Tri K 8)

lemma switch_moment (sym : ∀ a, Tri.Sym (Q a))
    (fac : ∀ a u v, eval C u (D.x a) v (D.x a) = (u-v)*Tri.value (Q a) u v)
    (p q k l : ℕ) :
    ∑ a, lagrangeWeight D.x a ^ 2 * D.x a ^ (k+l) *
      response (switched (T a) (η a)) D.u (Tri.value (Q a)) p q =
    Z T D.x D.u (fun a => Tri.value (Q a)) p q (k+l) +
      correction D η (traceInput (eval C) p q k l) := by
  simp only [Z,correction,LinearMap.coe_mk,AddHom.coe_mk,lagWt_eq_lagrangeWeight,
    ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  let A := fun i j => (D.u i - D.u j) * Tri.value (Q a) (D.u i) (D.u j) *
    (D.u i ^ p * D.u j ^ q)
  let bit := fun i => if η a i then (1:K) else 0
  have sw := Harborth.Family.Switch.switch (lagrangeWeight D.u) bit
    (fun i j => tourEntry (K:=K) ((T a).adj i j)) A
  rw [← sub_eq_iff_eq_add']
  have diff (B : Tournament (Fin 8)) :
      response B D.u (Tri.value (Q a)) p q =
        ∑ i, ∑ j, lagrangeWeight D.u i * lagrangeWeight D.u j *
          tourEntry (K:=K) (B.adj i j) * A i j := by
    simp only [response,lagWt_eq_lagrangeWeight,A]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [mul_right_comm _ (response _ _ _ _ _),← mul_sub,diff,diff]
  simp only [switched_entry]
  rw [sw,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sum,traceInput,fac,A,bit,pow_add]
  refine sum_congr rfl fun i _ => ?_
  rw [Tri.swap (sym a) (D.u j) (D.u i)]
  simp only [CharTwo.sub_eq_add]
  ring

#print axioms switch_moment
end
end Harborth.BasePaper.Spoke.Cubic
