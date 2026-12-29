import ThreeOdd47CorrectionShape
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

variable {A B : Submodule (K a b) (Poly a b)}

theorem PosA.against (z : ZeroSpaces G A B) (hm : 2 ≤ b) (w : PosA G j S) (hj : 1 ≤ j)
    (ht : GenB G B T) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * S.r i * T.r 0) = 0 := by
  let L : Poly a b := mono g h 0 0
  have ordinary (E : Poly a b) (he : L * E ∈ span a b (testA a b i)) :
      M G (wz * L * S.r i * E) = 0 := by
    rw [← w.van hj hm i _ he];congr 1;ring
  induction ht with
  | nil => simp [nilTail]
  | @head p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
    by_cases hi : i = 0
    · subst i
      have k := w.wide (L * p) (mono_span _ _ _ _ (z.dimB hp) (by intros;omega))
      rw [← k];congr 1;unfold L;ring
    exact ordinary _ (mono_span _ _ _ _ (z.dimB hp) (by unfold testA;intros;omega))
  
  | @pos k U hk u =>
    simp only [fixB,addHead,ite_true,mul_add,map_add,w.mixed u hj hk hg hh,zero_add]
    exact ordinary _ (mono_span _ _ _ _ (deltaB_mem U) (by unfold cutPosB testA;intros;omega))
  | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]

theorem PosB.against (z : ZeroSpaces G A B) (hm : 2 ≤ a) (w : PosB G j S) (hj : 1 ≤ j)
    (ht : GenA G A T) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * S.r i * T.r 0) = 0 := by
  let L : Poly a b := mono h g 0 0
  have ordinary (E : Poly a b) (he : L * E ∈ span a b (testB a b i)) :
      M G (wz * L * S.r i * E) = 0 := by
    rw [← w.van hj hm i _ he];congr 1;ring
  induction ht with
  | nil => simp [nilTail]
  | @head p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
    by_cases hi : i = 0
    · subst i
      have k := w.wide (L * p) (mono_span _ _ _ _ (z.dimA hp) (by intros;omega))
      rw [← k];congr 1;unfold L;ring
    exact ordinary _ (mono_span _ _ _ _ (z.dimA hp) (by unfold testB;intros;omega))
  | @center p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
    exact ordinary _ (mono_span _ _ _ _ hp (by unfold testB;intros;omega))
  | @pos k U hk u =>
    simp only [fixA,addHead,ite_true,mul_add,map_add,w.mixed u hj hk hg hh,zero_add]
    exact ordinary _ (mono_span _ _ _ _ (deltaA_mem U) (by unfold cutPosA testB;intros;omega))
  | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]

theorem GenA.positive (z : ZeroSpaces G A B) (hm : 2 ≤ b) (hs : GenA G A S)
    (ht : GenB G B T) (hg : g < i) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * S.r i * T.r 0) = 0 := by
  have hi : 0 < i := by omega
  induction hs with
  | nil => simp [nilTail]
  | head hp => simp [addHead,nilTail,hi.ne']
  | center hp => simp [addHead,nilTail,hi.ne']
  | pos hj w =>
    rw [fixA_high _ _ hi]
    exact w.against z hm hj ht (by omega) hh
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem GenA.against_pos (z : ZeroSpaces G A B) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hs : GenA G A S) (w : PosB G j T) (hj : 1 ≤ j) :
    M G (wz * S.r 0 * (fixB a b T).r 0) = 0 := by
  have p := w.against z ha hj hs (i:=0) (g:=0) (h:=0) (by omega) le_rfl
  rw [show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],mul_one] at p
  simp only [fixB,addHead,ite_true,mul_add,map_add]
  rw [hs.van z hb 0 _ (span_mono (by unfold cutPosB testA;intros;omega) (deltaB_mem T)),add_zero]
  rw [←p];congr 1;ring

#print axioms GenA.positive
#print axioms GenA.against_pos


theorem GenB.positive (z : ZeroSpaces G A B) (hm : 2 ≤ a) (hs : GenB G B S)
    (ht : GenA G A T) (hg : g < i) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * S.r i * T.r 0) = 0 := by
  have hi : 0 < i := by omega
  induction hs with
  | nil => simp [nilTail]
  | head hp => simp [addHead,nilTail,hi.ne']
  
  | pos hj w =>
    rw [fixB_high _ _ hi]
    exact w.against z hm hj ht (by omega) hh
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem GenB.against_pos (z : ZeroSpaces G A B) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hs : GenB G B S) (w : PosA G j T) (hj : 1 ≤ j) :
    M G (wz * S.r 0 * (fixA a b T).r 0) = 0 := by
  have p := w.against z hb hj hs (i:=0) (g:=0) (h:=0) (by omega) le_rfl
  rw [show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],mul_one] at p
  simp only [fixA,addHead,ite_true,mul_add,map_add]
  rw [hs.van z ha 0 _ (span_mono (by unfold cutPosA testB;intros;omega) (deltaA_mem T)),add_zero]
  rw [←p];congr 1;ring

#print axioms GenB.positive
#print axioms GenB.against_pos

end
end Harborth.ThreeOdd47.Slot.Lim
