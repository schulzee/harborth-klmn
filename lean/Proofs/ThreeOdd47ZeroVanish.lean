import ThreeOdd47ZeroCount
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
open LinearMap
variable (H : ZeroTests G)
theorem exceptional (Q : ker (pairA G)) (f : limB G 0) :
    M G (wz * (mono 0 0 0 b * Q.val.val) * (mono 0 0 a 0 * quotient G f H)) = 0 := by
  have h := qeq G H f
  have r := mix_right G H f.property (qsmall G H f) h Q.val.property
  have t := wide_trim _ _ (qsmall G H f) h
  have k := LinearMap.congr_fun (mem_ker.mp Q.property) ⟨_,t⟩
  change cutA G (xi * (wide0 f.val + mono 0 0 a 0 * top (quotient G f H)) * Q.val.val) = 0 at k
  rw [mul_add,add_mul,map_add] at k
  rw [splitM,mix_left G (qsmall G H f) Q.val.property,← CharTwo.add_eq_zero.mp k,add_comm]
  exact r

theorem test_Q (Q : ker (pairA G)) {E : Poly a b} (he : E ∈ span a b (testA a b 0)) :
    M G (wz * (mono 0 0 0 b * Q.val.val) * E) = 0 := by
  induction he using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,h,rfl⟩ := m
    unfold testA at h
    rw [test_left G Q.val.property (by omega) (by omega)]
    split
    · rw [← cutA_test,show xi * Q.val.val * mono i j s 0 = xi * mono i j s 0 * Q.val.val by ring]
      exact LinearMap.congr_fun (mem_ker.mp Q.property)
        ⟨mono i j s 0,mono_mem (P:=fun i j s t => i < a ∧ j ≤ b ∧ s < a ∧ t = 0) (by omega)⟩
    · rfl
  | zero => simp
  | add _ _ _ _ u v => rw [mul_add,map_add,u,v,zero_add]
  | smul c _ _ u => rw [mul_smul_comm,map_smul,u,smul_zero]

theorem test_P (f : limB G 0) {E : Poly a b} (he : E ∈ span a b (testB a b 0)) :
    M G (wz * (mono 0 0 a 0 * quotient G f H) * E) = 0 := by
  induction he using Submodule.span_induction with
  | mem p m =>
    obtain ⟨i,j,s,t,h,rfl⟩ := m
    unfold testB at h
    rw [test_right G (qsmall G H f) (by omega) (by omega)]
    split
    · rw [← qeq]
      exact H.low f f.property i j t (by omega) (by omega) (by omega)
    · rfl
  | zero => simp
  | add _ _ _ _ u v => rw [mul_add,map_add,u,v,zero_add]
  | smul c _ _ u => rw [mul_smul_comm,map_smul,u,smul_zero]

#print axioms exceptional
#print axioms test_Q
#print axioms test_P
end
end Harborth.ThreeOdd47.Slot.Lim
