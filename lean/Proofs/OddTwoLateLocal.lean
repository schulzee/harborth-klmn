import SevenDivideDeriv
import OddTwoLateDefs
import SpokeAlternationFixed

namespace Harborth.EvenStage.OddTwo.Late
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
open Harborth.BasePaper.Spoke.Seven (joint_columns)
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m d : ℕ}
set_option maxHeartbeats 2000000

omit [CharP K 2] in
lemma separate_axis (D : Data K (2*m+1) (2*d)) (T : Fin (2*m+1) → Tournament (Fin (2*d)))
    (Q : Fin (2*m+1) → K → K → K) (p q : ℕ)
    (z : ∀ t, t ≤ 2*m → Z T D.x D.u Q p q t = 0) (i : Fin (2*m+1)) :
    response (T i) D.u (Q i) p q = 0 := by
  have e : (fun b => lagWt D.x b ^ 2 * response (T b) D.u (Q b) p q) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero D.hx
    intro j
    exact z j.val (by omega)
  have nz : lagWt D.x i ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero D.hx i
  exact (mul_eq_zero.mp (congrFun e i)).resolve_left (pow_ne_zero 2 nz)

theorem local_diag (D : Data K (2*m+1) (2*d)) (adj : Adjacency D.matrix)
    (ind : D.JointIndependent) (hd : 3 ≤ d) (J : Func K)
    (tr : ∀ i, ∃ Q : Tri K (2*d), Tri.Sym Q ∧ Tri.Bound Q ∧
      ∀ u v, J u (D.x i) v (D.x i) = Tri.value Q u v)
    (diag : ∀ p k l : ℕ, p < d → k ≤ m → l ≤ m → (k=l ∨ k=l+1) →
      D.quad D.matrix (fun u s v y => (u+v) * J u s v y * u^p * v^p * s^k * y^l) = 0)
    (off : ∀ i j a b, i ≠ j → a ≠ b →
      D.matrix i a j b * J (D.u a) (D.x i) (D.u b) (D.x j) = 0) :
    ∀ i u, J u (D.x i) u (D.x i) = 0 := by
  choose Q sym cap val using tr
  let T := D.tournaments adj
  have zi (p : ℕ) (hp : p < d) (t : ℕ) (ht : t ≤ 2*m) :
      Z T D.x D.u (fun i => Tri.value (Q i)) p p t = 0 := by
    let k := (t+1)/2
    let l := t/2
    rw [show t=k+l by unfold k l; omega,← diag p k l hp (by unfold k; omega)
      (by unfold l; omega) (by unfold k l; omega)]
    simp only [Z,Data.quad,LinearMap.coe_mk,AddHom.coe_mk]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp only [response,mul_sum,sum_mul,lagWt_eq_lagrangeWeight,val,pow_add]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases h : a = b
      · subst b; simp [CharTwo.add_self_eq_zero]
      have e : tourEntry (K:=K) ((T i).adj a b) = D.matrix i a i b := by
        simp only [T,Data.tournaments,if_neg h,Data.matrix]
        split <;> simp
      rw [e,CharTwo.sub_eq_add]
      ring
    · intro j _ ne
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      by_cases h : a = b
      · subst b; simp [CharTwo.add_self_eq_zero]
      have e := off i j a b (Ne.symm ne) h
      linear_combination (lagrangeWeight D.x i * lagrangeWeight D.x j *
        lagrangeWeight D.u a * lagrangeWeight D.u b * (D.u a+D.u b) *
        D.u a^p * D.u b^p * D.x i^k * D.x j^l) * e
  have independent : Tri.Independent D.u := fun i =>
    joint_columns ind (fun j => if i = j then 1 else 0)
  intro i u
  rw [val]
  exact Tri.alternating D.hu (by omega) independent (sym i) (cap i) (T i)
    (fun p hp => separate_axis D T (fun a => Tri.value (Q a)) p p (zi p hp) i) u

#print axioms local_diag
end
end Harborth.EvenStage.OddTwo.Late
