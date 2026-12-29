import SevenIncidence
/-! Highest coefficient after inversion at row degree five. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Finset Polynomial Highest Coupled Extract NoPole
noncomputable section
variable {K : Type} [Field K] {d h : ℕ} {A B : MatrixU K 3 d h}
set_option maxHeartbeats 1600000

def top (B : MatrixU K 3 d h) (u v : K) :=
  ∑ p, ∑ q, if ey p = 5 then B p q * u^fx p * v^fx q else 0

lemma top_eq [Infinite K] {H : K → K → K} {J : K → K → K → K → K}
    (init : ∀ u s v y, initial B u s v y = (u+v)*(s+y)*J u s v y)
    (strip : ∀ u v y, Deg 3 (fun s => J u s v y - s^4 * H u v)) (u v : K) :
    top B u v = (u+v)*H u v := by
  obtain ⟨P,hP,ep⟩ := strip u v 1
  have eq : (∑ p, ∑ q, C (B p q * u^fx p * v^fx q) * X^ey p) =
      C (u+v) * ((X+1)*P + X^4*C (H u v) + X^5*C (H u v)) := by
    apply Polynomial.funext
    intro s
    simp only [eval_finsetSum,eval_mul,eval_C,eval_add,eval_pow,eval_X,eval_one,ep]
    refine Eq.trans ?_ ((init u s v 1).trans ?_)
    · refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [one_pow]; ring
    · ring
  have le : ((X+1)*P).natDegree < 5 :=
    natDegree_mul_le.trans_lt (by have h1 : (X+1 : K[X]).natDegree = 1 := by simpa only [map_one] using (natDegree_X_add_C (1:K))
                                  rw [h1]; omega)
  have ce := congrArg (fun p : K[X] => p.coeff 5) eq
  simpa only [top,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_add,coeff_eq_zero_of_natDegree_lt le,
    coeff_mul_C,ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul,zero_add,show (4:ℕ) ≠ 5 by decide,
    if_false,if_true,eq_comm] using ce


lemma scale_top (act : Active 2 A) {p q : Index 3 d h} (ne : A p q ≠ 0) (hp : p.k+2=h) :
    scale K p * scale K q * δ K^(p.j-d) = (δ K)⁻¹ := by
  obtain ⟨hk,_,hj⟩ := top_term act ne hp
  have n : δ K ≠ 0 := δ_ne
  unfold scale
  rw [hk,Nat.sub_eq_zero_of_le hj,zero_add,pow_add,pow_add,show δ K ^ h = δ K ^ (p.k+2) from congrArg (δ K ^ ·) hp.symm]
  simp only [pow_add]
  field_simp

lemma top_red {φ : K →+* Fr K} {c : Fr K} (act : Active 2 A)
    (red : ∀ p q, Red (c * φ (A p q) * scale K p * scale K q) (B p q))
    {u v : K} (eu : φ u = cst K u) (ev : φ v = cst K v) :
    Red (c * φ (raw A u v) * cst K u^2 / δ K) (top B u v) := by
  simp only [raw,top,map_sum,mul_sum,sum_mul,sum_div]
  apply Red.sum; intro p; apply Red.sum; intro q
  by_cases ne : A p q = 0
  · have b := (red p q).at_zero (by simp [ne])
    simpa [ne,b] using (Red.zero (K:=K))
  have := act p q ne
  by_cases hp : p.k+2=h
  · obtain ⟨hk,_,hj⟩ := top_term act ne hp
    have eq : fx q = q.j-3 := by unfold fx; omega
    have hred := (((red p q).mul (Red.var.pow (p.j-d))).mul
      ((Red.const u).pow (p.j+2))).mul ((Red.const v).pow (q.j-3))
    rw [if_pos hp,map_mul,map_mul,map_pow,map_pow,eu,ev]
    convert hred using 1
    · rw [← mul_assoc, mul_assoc (c * φ (A p q)) (scale K p), mul_assoc (c * φ (A p q)),
        scale_top act ne hp]
      ring
    · rw [eq]
      by_cases hj' : p.j ≤ d
      · rw [Nat.sub_eq_zero_of_le hj',pow_zero,mul_one,if_pos (by unfold ey; omega),
          show fx p=p.j+2 by unfold fx; omega]
      · rw [if_neg (by unfold ey; omega),zero_pow (by omega),mul_zero,zero_mul,zero_mul]
  · rw [if_neg hp,if_neg (by unfold ey; omega)]
    simpa using (Red.zero (K:=K))

#print axioms top_eq
#print axioms top_red
end
end Harborth.BasePaper.Spoke.Seven
