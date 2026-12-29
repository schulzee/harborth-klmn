import ThreeOdd47CorrectionMixed
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

variable {A B : Submodule (K a b) (Poly a b)}

theorem PosA.shape (z : PosA G j S) (hj : 1 ≤ j) (i : ℕ) :
    (fixA a b S).e i ∈ span a b (shapeA a b i) := by
  by_cases hi : i = 0
  · subst i
    have e : S.e 0 + deltaA a b S ∈ span a b (fun x y s t => ¬cutPosA a b x y s t) :=
      (separate_head (S.e 0) (cutPosA a b)).choose_spec.2
    have k : S.e 0 + deltaA a b S ∈ span a b
        (fun x y s t => kindA a b j 0 x y s t ∨ cutPosA a b x y s t) :=
      Submodule.add_mem _ (span_mono (by intros;left;assumption) (z.kind 0))
        (span_mono (by intros;right;assumption) (deltaA_mem S))
    exact span_mono (by unfold kindA cutPosA shapeA;intros;omega) (span_both k e)
  rw [fixA_e _ _ (by omega)]
  by_cases ij : j < i
  · have h := S.recurs i
    rw [z.high _ ij,z.high _ (by omega),mul_zero,add_zero] at h
    rw [←h];exact Submodule.zero_mem _
  exact span_mono (by unfold kindA shapeA;intros;omega) (z.kind i)

theorem GenA.dim (z : ZeroSpaces G A B) (hs : GenA G A S) (i : ℕ) :
    S.e i ∈ span a b (shapeA a b i) := by
  induction hs with
  | nil => exact Submodule.zero_mem _
  | head hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact span_mono (by unfold shapeA; intros; omega) (z.dimA hp)
    exact Submodule.zero_mem _
  | center hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact span_mono (by unfold shapeA; intros; omega) hp
    exact Submodule.zero_mem _
  | pos hj w => exact w.shape hj i
  | add _ _ u v => exact Submodule.add_mem _ u v
  | scale c _ u => exact Submodule.smul_mem _ c u

theorem GenA.van (z : ZeroSpaces G A B) (hm : 2 ≤ b) (hs : GenA G A S)
    (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testA a b i)) :
    M G (wz * S.r i * E) = 0 := by
  induction hs with
  | nil => simp [nilTail]
  | head hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    next hi => subst i; exact z.vanA _ hp _ he
    simp
  | center hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact central_prod hp (span_mono (by unfold testA;intros;omega) he)
    simp
  | @pos j T hj w =>
    simp only [fixA,addHead]
    split
    · rw [mul_add,add_mul,map_add,w.van hj hm i E he,zero_add,mul_assoc]
      apply pre_free
      exact span_mul (deltaA_mem T) he (by unfold cutPosA testA;intros;omega)
    exact w.van hj hm i E he
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

#print axioms GenA.dim
#print axioms GenA.van


theorem PosB.shape (z : PosB G j S) (hj : 1 ≤ j) (i : ℕ) :
    (fixB a b S).e i ∈ span a b (shapeB a b i) := by
  by_cases hi : i = 0
  · subst i
    have e : S.e 0 + deltaB a b S ∈ span a b (fun x y s t => ¬cutPosB a b x y s t) :=
      (separate_head (S.e 0) (cutPosB a b)).choose_spec.2
    have k : S.e 0 + deltaB a b S ∈ span a b
        (fun x y s t => kindB a b j 0 x y s t ∨ cutPosB a b x y s t) :=
      Submodule.add_mem _ (span_mono (by intros;left;assumption) (z.kind 0))
        (span_mono (by intros;right;assumption) (deltaB_mem S))
    exact span_mono (by unfold kindB cutPosB shapeB;intros;omega) (span_both k e)
  rw [fixB_e _ _ (by omega)]
  by_cases ij : j < i
  · have h := S.recurs i
    rw [z.high _ ij,z.high _ (by omega),mul_zero,add_zero] at h
    rw [←h];exact Submodule.zero_mem _
  exact span_mono (by unfold kindB shapeB;intros;omega) (z.kind i)

theorem GenB.dim (z : ZeroSpaces G A B) (hs : GenB G B S) (i : ℕ) :
    S.e i ∈ span a b (shapeB a b i) := by
  induction hs with
  | nil => exact Submodule.zero_mem _
  | head hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact span_mono (by unfold shapeB; intros; omega) (z.dimB hp)
    exact Submodule.zero_mem _
  
  | pos hj w => exact w.shape hj i
  | add _ _ u v => exact Submodule.add_mem _ u v
  | scale c _ u => exact Submodule.smul_mem _ c u

theorem GenB.van (z : ZeroSpaces G A B) (hm : 2 ≤ a) (hs : GenB G B S)
    (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testB a b i)) :
    M G (wz * S.r i * E) = 0 := by
  induction hs with
  | nil => simp [nilTail]
  | head hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    next hi => subst i; exact z.vanB _ hp _ he
    simp
  
  | @pos j T hj w =>
    simp only [fixB,addHead]
    split
    · rw [mul_add,add_mul,map_add,w.van hj hm i E he,zero_add,mul_assoc]
      apply pre_free
      exact span_mul (deltaB_mem T) he (by unfold cutPosB testB;intros;omega)
    exact w.van hj hm i E he
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

#print axioms GenB.dim
#print axioms GenB.van

end
end Harborth.ThreeOdd47.Slot.Lim
