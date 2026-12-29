import EqualHankelRegular

/-! Section 8. Identify the second-list nodes inside each disjoint block.
An injective stack in each block gives full rank at this specialization. -/
namespace Harborth.EvenStage.Eight
open Harborth.EqualHankel.Regular Finset
open scoped Classical
noncomputable section
variable {K I X Y : Type} [Field K] [Fintype I] [Fintype X] [Fintype Y] {n : ℕ}

def systemMat (n : ℕ) (T : I → (X → K) →ₗ[K] (Y → K)) (S : Finset I) (s : I → K) :
    Matrix (S × Y) (Fin n × X) K := Matrix.of fun a i =>
      s a.1.val ^ i.1.val * T a.1.val (Pi.single i.2 1) a.2

omit [Fintype I] [Fintype Y] in
lemma system_apply (T : I → (X → K) →ₗ[K] (Y → K)) (S : Finset I) (s : I → K)
    (z : Fin n × X → K) (a : S) (j : Y) :
    (systemMat n T S s).mulVec z (a,j) =
    T a.val (∑ i : Fin n, s a.val ^ i.val • fun x => z (i,x)) j := by
  have e (i : Fin n) : (fun x => z (i,x)) = ∑ x, z (i,x) • Pi.single x (1:K) := by
    funext y
    simp [Finset.sum_apply,Pi.single_apply]
  simp only [Matrix.mulVec,dotProduct,systemMat,Matrix.of_apply,Fintype.sum_prod_type]
  conv_rhs => simp only [e]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

omit [Fintype I] [Fintype Y] in
lemma system_injective (T : I → (X → K) →ₗ[K] (Y → K)) (S : Finset I) (s : I → K)
    (t : Fin n → K) (hin : Function.Injective t) (B : Fin n → Finset I)
    (sub : ∀ i, B i ⊆ S) (node : ∀ i, ∀ a ∈ B i, s a = t i)
    (inj : ∀ i, ∀ v, (∀ a ∈ B i, T a v = 0) → v = 0) :
    Function.Injective (systemMat n T S s).mulVec := by
  intro z w eq
  have h (i : Fin n) : (∑ r : Fin n, t i ^ r.val • fun x => z (r,x)) =
      ∑ r : Fin n, t i ^ r.val • fun x => w (r,x) := by
    apply sub_eq_zero.mp
    apply inj i
    intro a ha
    rw [map_sub,sub_eq_zero,← node i a ha]
    funext j
    have e := congrFun eq (⟨a,sub i ha⟩,j)
    rw [system_apply,system_apply] at e
    exact e
  funext ⟨i,x⟩
  have e : Matrix.mulVec (Matrix.vandermonde t) (fun r => z (r,x)) =
      Matrix.mulVec (Matrix.vandermonde t) (fun r => w (r,x)) := by
    funext j
    simpa only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul] using congrFun (h j) x
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hin) e) i

omit [Fintype I] in
theorem no_blocks [Infinite K] (F : Subfield K) (s : I → K) (hs : AlgebraicIndependent F s)
    (T : I → (X → K) →ₗ[K] (Y → K)) (ht : ∀ a v, (∀ i, v i ∈ F) → ∀ j, T a v j ∈ F)
    (P : Fin n → X → K) (hp : P ≠ 0) (S : Finset I)
    (eq : ∀ a ∈ S, T a (∑ i, s a ^ i.val • P i) = 0)
    (B : Fin n → Finset I) (sub : ∀ i, B i ⊆ S)
    (dis : ∀ i j a, a ∈ B i → a ∈ B j → i = j)
    (inj : ∀ i, ∀ v, (∀ a ∈ B i, T a v = 0) → v = 0) : False := by
  let t := Infinite.natEmbedding K
  let y (a : I) := if h : ∃ i, a ∈ B i then t h.choose.val else 0
  have node (i) (a) (ha : a ∈ B i) : y a = t i.val := by
    have e : ∃ j, a ∈ B j := ⟨i,ha⟩
    unfold y; rw [dif_pos e,dis _ i a e.choose_spec ha]
  have hin := system_injective T S y (fun i : Fin n => t i.val)
    (t.injective.comp Fin.val_injective) B sub node inj
  have le : (systemMat n T S y).rank ≤ (systemMat n T S s).rank := by
    apply Harborth.EqualHankel.Regular.rank_le (v:=y) hs
    intro a i
    apply Spec.mul
    · simpa using Spec.ofPoly (R:=F) (u:=s) (v:=y) (MvPolynomial.X a.1.val ^ i.1.val)
    · have h := ht a.1.val (Pi.single i.2 1) (fun x => by
        simp only [Pi.single_apply]; split <;> simp) a.2
      have hc := Spec.ofPoly (R:=F) (u:=s) (v:=y) (MvPolynomial.C (⟨_,h⟩ : F))
      rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C] at hc
      exact hc
  have full : Function.Injective (systemMat n T S s).mulVec := by
    rw [Matrix.mulVec_injective_iff,linearIndependent_iff_card_eq_finrank_span,Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols] at hin ⊢
    exact le_antisymm (hin.le.trans le) (Matrix.rank_le_card_width _)
  have hz : (systemMat n T S s).mulVec (Function.uncurry P) = (systemMat n T S s).mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext ⟨a,j⟩
    rw [system_apply]
    exact congrFun (eq _ a.property) j
  exact hp (funext fun i => funext fun x => congrFun (full hz) (i,x))

#print axioms no_blocks
end
end Harborth.EvenStage.Eight
