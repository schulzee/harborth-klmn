import EvenStageAuxiliary
/-! Theorem B, order two. Source masks on at most d−1−min(2,a−2)
column labels extend local moments by Vandermonde separation. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n a d : ℕ}

omit [CharP K 2] in
lemma powers_vanish (I : Finset (Fin n)) {N : ℕ} (thin : I.card ≤ N)
    {x : Fin n → K} (injX : Function.Injective x)
    (v : Fin n → K) (supp : ∀ b ∉ I, v b = 0)
    (z : ∀ l < N, (∑ b, v b * x b ^ l) = 0) : v = 0 := by
  let e := (Fintype.equivFin I).symm
  let f : Fin (Fintype.card I) → Fin n := fun i => (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have eq : v ∘ f = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (injX.comp inj)
    intro i
    rw [← z i.val (by have h := Fintype.card_coe I; omega)]
    apply Fintype.sum_of_injective f inj
    · intro b out
      have hb : b ∉ I := fun t => out ⟨e.symm ⟨b,t⟩,by simp [f]⟩
      rw [supp b hb,zero_mul]
    exact fun _ => rfl
  funext b
  by_cases t : b ∈ I
  · simpa [f] using congrFun eq (e.symm ⟨b,t⟩)
  exact supp b t

variable (G : Grid K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)
def faceSize (a d : ℕ) := d-1-min 2 (a-2)

structure FaceSources where
  I : Finset (Fin (2*d))
  thin : I.card ≤ faceSize a d
  L : Fin (2*a) → Fin (2*d) → Fin (2*d) → K
  clean : ∀ b, ∃ A B : Fin (2*d) → K, ∀ i j, i ≠ j → ψ i b j = L b i j + A i + B j
  outside : ∀ i ∉ I, ∀ b j, L b i j = 0

variable {ψ} (R : FaceSources ψ) {J : Coeff K}

def sourceValue (k m l : ℕ) (J : Coeff K) (i : Fin (2*d)) :=
  ∑ b, ∑ j, lagrangeWeight G.s b * lagrangeWeight G.u i * lagrangeWeight G.u j *
    R.L b i j * (G.u i+G.u j) * G.onRows J k (G.u i) (G.u j) (G.s b) * G.u j^m * G.s b^l

include R
theorem face_test_eq (s : Supported a d J) {c k r m : ℕ}
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hk : k+c ≤ a) (hr : r < d-c) (hm : m < d+c) (l : ℕ) :
    G.rowBracket ψ J k r m l = ∑ i, G.sourceValue R k m l J i * G.u i^r := by
  unfold rowBracket rowMoment
  rw [← Finset.sum_add_distrib]
  simp only [sourceValue,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨A,B,h⟩ := R.clean b
  have e := local_clean G.hu G.col (G.row_slice s hc hc' hk (G.s b)) hc hr hm
    (fun i j => ψ i b j) (R.L b) A B h
  refine Eq.trans (b:=lagrangeWeight G.s b * localTest G.u (fun i j => ψ i b j)
    (fun u v => G.onRows J k u v (G.s b)) r m * G.s b^l) ?_ ?_
  · simp only [localTest,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold tested; ring
  rw [e]
  simp only [localTest,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold tested; ring

theorem face_extend (s : Supported a d J) {c k m l : ℕ}
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hk : k+c ≤ a) (hm : m < d+c)
    (bound : faceSize a d ≤ d-c)
    (z : ∀ r < faceSize a d, G.rowBracket ψ J k r m l = 0) :
    ∀ r < d-c, G.rowBracket ψ J k r m l = 0 := by
  have e : G.sourceValue R k m l J = 0 := by
    apply powers_vanish R.I R.thin G.hu
    · intro i hi
      simp [sourceValue,R.outside i hi]
    intro r hr
    rw [← G.face_test_eq R s hc hc' hk (by omega) hm]
    exact z r hr
  intro r hr
  rw [G.face_test_eq R s hc hc' hk hr hm,e]
  simp

#print axioms face_extend
end
end Harborth.EvenScalar.Grid
