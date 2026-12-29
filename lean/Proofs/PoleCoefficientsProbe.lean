import PoleCoefficientsRow

/-! Dual monomial functionals from the two node lists. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a d i L n : ℕ}
    (D : Data K (2*a+1) (2*d))

abbrev Index (a d : ℕ) := Fin (2*d) × Fin (2*a+1)

def mon (p q : Index a d) : Func K := mono p.1 p.2 q.1 q.2

def dual (x : Fin n → K) (e : Fin n) (k : Fin n) :=
  (Lagrange.basis univ x k).coeff e

open Polynomial in
lemma dual_power {x : Fin n → K} (hx : Function.Injective x) (e f : Fin n) :
    ∑ k, dual x e k * x k ^ f.val = if e = f then 1 else 0 := by
  have he : X ^ f.val = Lagrange.interpolate univ x (fun k => x k ^ f.val) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hx.injOn
    · rw [degree_X_pow,card_univ,Fintype.card_fin]; exact_mod_cast f.isLt
    intro k _; simp
  have h := congrArg (fun P : K[X] => P.coeff e) he
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at h
  simpa [dual, mul_comm,Fin.ext_iff,eq_comm] using h.symm

def probe (p q : Index a d) : Func K →ₗ[K] K where
  toFun W := ∑ i, ∑ j, ∑ k, ∑ l, dual D.u p.1 i * dual D.x p.2 j * dual D.u q.1 k *
    dual D.x q.2 l * W (D.u i) (D.x j) (D.u k) (D.x l)
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma probe_mon (p q b c : Index a d) :
    probe D p q (mon b c) = if p=b ∧ q=c then 1 else 0 := by
  trans (∑ i, dual D.u p.1 i * D.u i ^ b.1.val) * ((∑ j, dual D.x p.2 j * D.x j ^ b.2.val) *
    ((∑ k, dual D.u q.1 k * D.u k ^ c.1.val) * (∑ l, dual D.x q.2 l * D.x l ^ c.2.val)))
  · simp only [probe,LinearMap.coe_mk,AddHom.coe_mk,mon,mono]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [dual_power D.hu,dual_power D.hx,dual_power D.hu,dual_power D.hx]
  simp [Prod.ext_iff,ite_and]; split_ifs <;> rfl

end
end Harborth.PoleCoefficients
