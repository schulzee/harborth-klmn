import SplitAllLossCount
import SpokeExtractSlice
/-! #142 Lemma 2. Each unordered pair may have a different orientation. -/
namespace Harborth.SplitAll
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.EvenStage.Tri
open Harborth.BasePaper.Spoke.Extract Finset
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 1600000

lemma moment_slice {m : ℕ} {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K m} (hb : ∀ i j, f i j ≠ 0 → i.val+j.val+2 ≤ n) (p q : ℕ) (cap : p+q < n) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * value f (u i) (u j) * (u i ^ p * u j ^ q)) = 0 := by
  simp only [value,Finset.sum_mul,Finset.mul_sum]
  rw [interchange]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases h : f r t = 0
  · simp [h]
  have bound := hb r t h
  trans f r t * plain u 0 (mono (r.val+p) 0 (t.val+q) 0)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,mono,pow_add,pow_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [plain_mono u hu _ (by omega),mul_zero]

variable [CharP K 2] {u : Fin n → K}

lemma cell_diag (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (f : Slice K m) (cap : ∀ i j, f i j ≠ 0 → i.val+j.val+2 ≤ n)
    (cross : ∀ i j, i ≠ j → at2 f (u i) (u j) * at2 f (u j) (u i) = 0) (i : Fin n) :
    at2 f (u i) (u i) = 0 := by
  let W (i j) := lagWt u i * lagWt u j * u i * at2 f (u i) (u j) * at2 f (u j) (u i)
  have z : (∑ i, ∑ j, W i j) = 0 := by
    trans ∑ i, ∑ j, lagWt u i * lagWt u j * u i * at2 f (u i) (u j) *
        (∑ k, ∑ l, f k l * u j^k.val * u i^l.val)
    · rfl
    simp only [mul_sum]
    rw [interchange]
    refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
    by_cases h : f k l = 0
    · simp [h]
    have := cap k l h
    rw [← mul_zero (f k l),← moment_slice hu cap (l.val+1) k.val (by omega),mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by unfold value at2;rw [pow_succ];ring
  have diag : ∑ i, u i * (lagWt u i * at2 f (u i) (u i))^2 = 0 := by
    rw [← z]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · unfold W;ring
    intro j _ ne
    unfold W
    rw [mul_assoc,cross i j ne.symm,mul_zero]
  obtain ⟨D,hD⟩ := ind (fun j => if i = j then 1 else 0)
  have diff := congrArg D diag
  simp only [map_sum,map_zero,D.leibniz,deriv_square,hD,smul_eq_mul,mul_zero,zero_add,
    mul_ite,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true] at diff
  have ne : lagWt u i ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero hu i
  by_contra bad
  exact pow_ne_zero 2 (mul_ne_zero ne bad) diff

theorem cell_zero (hu : Function.Injective u) (ind : SixColumn.Independent u) (hn : 0 < n)
    (f : Slice K m) (cap : ∀ i j, f i j ≠ 0 → i.val+j.val+2 ≤ n)
    (cross : ∀ i j, i ≠ j → at2 f (u i) (u j) * at2 f (u j) (u i) = 0) : f = 0 := by
  induction m with
  | zero => funext i;exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨g,step⟩ := divide f hu hn (fun i j nz => by have := cap i j nz;omega)
      (cell_diag hu ind f cap cross)
    have gz : g = 0 := by
      apply ih
      · intro i j ne
        obtain ⟨⟨r,s,_,e,nz⟩,_⟩ := witnesses (A:=f) (P:=poly g) step
          (i:=i.val) (j:=j.val) (by rwa [poly_coeff])
        have := cap r s nz
        omega
      intro i j ne
      have z := cross i j ne
      rw [step.eval,step.eval,mul_mul_mul_comm] at z
      have a : u i + u j ≠ 0 := by rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr (hu.ne ne)
      exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero a (by rwa [add_comm]))
    funext i j
    rw [← poly_coeff f i j,show poly f = _ from step,gz]
    simp [poly,univPoly]

#print axioms cell_zero
end
end Harborth.SplitAll
