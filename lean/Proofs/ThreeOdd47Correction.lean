import ThreeOdd47LiftPos
import ThreeOdd47Correct
import ThreeOdd47TransferSupport
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 1200000

def plus (S T : Tail a b) : Tail a b where
  e i := S.e i + T.e i
  r i := S.r i + T.r i
  recurs i := by rw [S.recurs i,T.recurs i]; ring
  finite := by
    obtain ⟨n,h⟩ := S.finite
    obtain ⟨m,k⟩ := T.finite
    exact ⟨n+m,fun i hi => by rw [h i (by omega),k i (by omega),zero_add]⟩

def scaleTail (c : K a b) (T : Tail a b) : Tail a b where
  e i := c • T.e i
  r i := c • T.r i
  recurs i := by rw [T.recurs i,smul_add,mul_smul_comm]
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n,fun i hi => by rw [h i hi,smul_zero]⟩

theorem separate_head (f : Poly a b) (P : Pred) :
    ∃ d ∈ span a b P, f+d ∈ span a b (fun x y s t => ¬P x y s t) := by
  have hf : f ∈ span a b (fun _ _ _ _ => True) := span_all _
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨x,y,s,t,_,rfl⟩ := h
    by_cases h : P x y s t
    · exact ⟨_,Submodule.neg_mem _ (mono_mem h),by simp⟩
    exact ⟨0,Submodule.zero_mem _,by rw [add_zero]; exact mono_mem h⟩
  | zero => exact ⟨0,by simp⟩
  | add f g _ _ ih ik =>
    obtain ⟨d,hd,ed⟩ := ih
    obtain ⟨c,hc,ec⟩ := ik
    exact ⟨_,Submodule.add_mem _ hd hc,by rw [add_add_add_comm];exact Submodule.add_mem _ ed ec⟩
  | smul c f _ ih =>
    obtain ⟨d,hd,ed⟩ := ih
    exact ⟨_,Submodule.smul_mem _ c hd,by rw [← smul_add];exact Submodule.smul_mem _ c ed⟩

def cutPosA (a b : ℕ) : Pred := fun x y s t => x=a ∧ y<b ∧ s+1=a ∧ t<b
def deltaA (a b : ℕ) (T : Tail a b) := (separate_head (T.e 0) (cutPosA a b)).choose
def fixA (a b : ℕ) (T : Tail a b) := addHead T (deltaA a b T)
theorem fixA_e (T : Tail a b) (i : ℕ) (hi : 0 < i) : (fixA a b T).e i = T.e i := by
  simp [fixA,addHead,hi.ne']
theorem fixA_high (T : Tail a b) (i : ℕ) (hi : 0 < i) : (fixA a b T).r i = T.r i := by
  simp [fixA,addHead,hi.ne']
theorem deltaA_mem (T : Tail a b) : deltaA a b T ∈ span a b (cutPosA a b) :=
  (separate_head (T.e 0) (cutPosA a b)).choose_spec.1

inductive GenA (G : B1 a b 1) (A : Submodule (K a b) (Poly a b)) : Tail a b → Prop
  | nil : GenA G A (nilTail a b)
  | head {p} (hp : p ∈ A) : GenA G A (addHead (nilTail a b) p)
  | center {p} (hp : p ∈ central a b) : GenA G A (addHead (nilTail a b) p)
  | pos {j T} (hj : 1 ≤ j) (h : PosA G j T) : GenA G A (fixA a b T)
  | add {S T} (hs : GenA G A S) (ht : GenA G A T) : GenA G A (plus S T)
  | scale (c : K a b) {T} (ht : GenA G A T) : GenA G A (scaleTail c T)

def cutPosB (a b : ℕ) : Pred := fun x y s t => y=b ∧ x<a ∧ t+1=b ∧ s<a
def deltaB (a b : ℕ) (T : Tail a b) := (separate_head (T.e 0) (cutPosB a b)).choose
def fixB (a b : ℕ) (T : Tail a b) := addHead T (deltaB a b T)
theorem fixB_e (T : Tail a b) (i : ℕ) (hi : 0 < i) : (fixB a b T).e i = T.e i := by
  simp [fixB,addHead,hi.ne']
theorem fixB_high (T : Tail a b) (i : ℕ) (hi : 0 < i) : (fixB a b T).r i = T.r i := by
  simp [fixB,addHead,hi.ne']
theorem deltaB_mem (T : Tail a b) : deltaB a b T ∈ span a b (cutPosB a b) :=
  (separate_head (T.e 0) (cutPosB a b)).choose_spec.1

inductive GenB (G : B1 a b 1) (B : Submodule (K a b) (Poly a b)) : Tail a b → Prop
  | nil : GenB G B (nilTail a b)
  | head {p} (hp : p ∈ B) : GenB G B (addHead (nilTail a b) p)
  
  | pos {j T} (hj : 1 ≤ j) (h : PosB G j T) : GenB G B (fixB a b T)
  | add {S T} (hs : GenB G B S) (ht : GenB G B T) : GenB G B (plus S T)
  | scale (c : K a b) {T} (ht : GenB G B T) : GenB G B (scaleTail c T)

#print axioms separate_head
end
end Harborth.ThreeOdd47.Slot.Lim
