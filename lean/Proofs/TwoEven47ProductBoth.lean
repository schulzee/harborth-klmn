import TwoEven47ProductSelf
namespace Harborth.TwoEven47.Positive
open Even47 Even47.Ordered Even47.Path Finset Special
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

theorem over_reverse {P : ℕ → Powers → Prop} {J : Slot a d}
    (hw : ∀ i, i ≤ k → w i ∈ spanOf (P i))
    (ok : ∀ i, i ≤ k → ∀ g, P i g →
      M D (wz a d * J * mono (raise i g).flip) = 0) :
    M D (wz a d * J * rev (tail k 0 w)) = 0 := by
  change M D (wz a d * J * flipMap a d (tail k 0 w)) = 0
  simp only [tail,Nat.sub_zero,zero_add,map_sum,mul_sum]
  apply sum_eq_zero
  intro i hi
  have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have e := hw i h
  generalize w i = E at e ⊢
  induction e using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    rw [V_power]
    change M D (wz a d * J * rev (mono _)) = 0
    rw [rev_mono]
    exact ok i h g hg
  | zero => simp
  | add _ _ _ _ x y => rw [mul_add,map_add,mul_add,map_add,x,y,add_zero]
  | smul c _ _ x => rw [mul_smul_comm,map_smul,mul_smul_comm,map_smul,x,smul_zero]

theorem selfA (R : ReadyA D j z) (hz : ∀ i, i ≤ j → z i ∈ spanOf (ShapeA a d j i))
    (hk : 0 < k) (hw : ∀ i, i ≤ k → w i ∈ spanOf (ShapeA a d k i)) :
    M D (wz a d * tail j 0 z * rev (tail k 0 w)) = 0 := by
  refine over_reverse hw ?_
  intro i hi g hg
  refine like_product (i:=i) R.same R.correction hz ?_ ?_ ?_ ?_
  · unfold deltaA; intros; omega
  · unfold ShapeA; intros; omega
  · unfold ShapeA at hg; simp only [Powers.flip,raise]; omega
  · intro le
    apply R.tests i le
    unfold ShapeA at hg
    simp only [testA,Powers.flip,raise]
    omega

#print axioms selfA

theorem selfB (R : ReadyB D j z) (hz : ∀ i, i ≤ j → z i ∈ spanOf (ShapeB a d j i))
    (hk : 0 < k) (hw : ∀ i, i ≤ k → w i ∈ spanOf (ShapeB a d k i)) :
    M D (wz a d * tail j 0 z * rev (tail k 0 w)) = 0 := by
  refine over_reverse hw ?_
  intro i hi g hg
  refine like_product (i:=i) R.same R.correction hz ?_ ?_ ?_ ?_
  · unfold deltaB; intros; omega
  · unfold ShapeB; intros; omega
  · unfold ShapeB at hg; simp only [Powers.flip,raise]; omega
  · intro le
    apply R.tests i le
    unfold ShapeB at hg
    simp only [testB,Powers.flip,raise]
    omega

#print axioms selfB

end
end Harborth.TwoEven47.Positive
