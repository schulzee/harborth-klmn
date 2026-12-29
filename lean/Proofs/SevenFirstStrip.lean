import SevenFirstDefs
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

abbrev Index (d : ℕ) := Atom 3 d 2

lemma support (z : Index d) :
    z.val.1.1.val ≤ d ∧ z.val.2.1.val ≤ d ∧ z.val.1.1.val + z.val.2.1.val + 2 ≤ 2*d ∧
    (z.val.1.2.val = 4 → z.val.2.2.val = 0) ∧
    (z.val.2.2.val = 4 → z.val.1.2.val = 0) ∧
    z.val.1.1.val < d ∧
    (z.val.2.1.val = d → z.val.1.2.val = 0 ∧ 1 ≤ z.val.2.2.val) := by
  have e := z.property
  simp only [orig,caps] at e
  omega

variable (C : Coeff K 3 d 2)

def topTerm (z : Index d) (u v : K) :=
  (if z.val.1.2.val = 4 then u ^ z.val.1.1.val * v ^ z.val.2.1.val else 0) -
  (if z.val.2.2.val = 4 then u ^ z.val.2.1.val * v ^ z.val.1.1.val else 0)

def topH (u v : K) := ∑ z, C z * topTerm z u v

lemma stripTerm (z : Index d) (u v y : K) :
    Deg 3 (fun s => alt z u s v y - s^4 * topTerm z u v) := by
  let termP (i j : Slot 3 d 2) :=
    if i.2.val = 4 then 0 else
      Polynomial.C (u^i.1.val * term j v y) * Polynomial.X ^ i.2.val
  have cap (i j) : (termP i j).natDegree ≤ 3 := by
    unfold termP
    split
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
        (by have := i.2.isLt; simp at this; omega))
  refine ⟨termP z.val.1 z.val.2 - termP z.val.2 z.val.1,
    Polynomial.natDegree_sub_le _ _ |>.trans (max_le (cap _ _) (cap _ _)),fun s => ?_⟩
  have e := support z
  simp only [Polynomial.eval_sub,termP,topTerm,alt,term]
  split_ifs <;> simp only [Polynomial.eval_zero,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] <;>
    first | omega | ring1 | (simp only [show z.val.1.2.val = 4 by omega,
      show z.val.2.2.val = 0 by omega,pow_zero]; ring) |
      (simp only [show z.val.2.2.val = 4 by omega,
      show z.val.1.2.val = 0 by omega,pow_zero]; ring)

lemma strip_top (u v y : K) : Deg 3 (fun s => eval C u s v y - s^4 * topH C u v) := by
  refine (Deg.sum (F:=fun z s => C z * (alt z u s v y - s^4 * topTerm z u v))
    (fun z => (stripTerm z u v y).scale (C z))).eq ?_
  intro s
  simp only [eval,topH,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by ring

end
end Harborth.BasePaper.Spoke.Seven

