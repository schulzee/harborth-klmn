import Even47CubeLocal
namespace Harborth.Even47.Cube
open Finset Polynomial
noncomputable section
variable {a d j l α β : ℕ} {D : B1 a d} {f : Coef a d j} {g : Coef a d l}
set_option maxHeartbeats 1000000

theorem poly_coeff (f : Coef a d j) (i : U a d j) (n : Fin (a+d)) :
    (poly f i).coeff n.val = f (i.1,i.2,n) := by
  simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow]
  simp [Fin.val_inj]

theorem common_iff (ha : 2 ≤ a) (hd : 2 ≤ d) :
    f ∈ common D j ↔
      f ∈ LinearMap.ker (zeroA a d j).mulVecLin ∧
      f ∈ LinearMap.ker (zeroB a d j).mulVecLin ∧
      f ∈ LinearMap.ker (moments D j).mulVecLin ∧
      (∀ i, (poly f i).degree < ↑(a+d-P a d)) ∧
      ∃ G, Interp D f G := by
  constructor
  · exact fun hf => ⟨hf.1.1.1.1,hf.1.1.1.2,hf.1.1.2,poly_degree hf,interpolate ha hd hf⟩
  rintro ⟨hA,hB,hm,hf,G,hG⟩
  refine ⟨⟨⟨⟨hA,hB⟩,hm⟩,?_⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    funext i
    unfold high
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
    split
    next h =>
      rw [← poly_coeff f i.1 ⟨_,h⟩]
      exact (degree_lt_iff_coeff_zero _ _).mp (hf i.1) _ (Nat.le_add_right _ _)
    · rfl
  · apply (interpolant_iff D f hm (p_le ha hd)).mpr
    intro i
    refine ⟨G i,hG i,?_⟩
    rintro Q ⟨hQ,e⟩
    have inj : Function.Injective (lam (a:=a) (d:=d)) := node_injective.comp Sum.inr_injective
    have le : (↑(a+d-P a d) : WithBot ℕ) ≤ ↑(univ : Finset (T a d)).card := by
      norm_cast
      simp [T,A]; omega
    exact Polynomial.eq_of_degrees_lt_of_eval_index_eq univ inj.injOn
      (hQ.trans_le le) ((hG i).1.trans_le le) fun t _ => (e t).trans ((hG i).2 t).symm

/-- L6.3 in the original variables. Inner X is Z, outer X is W. -/
theorem identity (ha : 2 ≤ a) (hd : 2 ≤ d) (hf : f ∈ common D j) (hg : g ∈ common D l)
    {G : Test a d j → (K a d)[X]} {H : Test a d l → (K a d)[X]}
    (hG : Interp D f G) (hH : Interp D g H) (hα : α ≤ j+l) (hβ : β ≤ j+l) :
    (∑ i : U a d l, C (G (index hα hβ i)) * (poly g i).map C) +
    (∑ i : U a d j, C (poly f i) *
      (H (index (show α ≤ l+j by omega) (show β ≤ l+j by omega) i)).map C) = 0 := by
  apply taylor_injective X
  have h := binary_cube ha hd hf hg hG hH hα hβ
  rw [shiftQ,Fintype.sum_sum_type] at h
  simp only [_root_.map_add,_root_.map_sum,taylor_mul,taylor_C,_root_.map_zero]
  exact h

#print axioms common_iff
#print axioms identity
end
end Harborth.Even47.Cube
