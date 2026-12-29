import TwoOdd47GridPos
import TwoOdd47Defs
import ThreeOdd47CorrectionMixed
namespace Harborth.TwoOdd47
open Finset Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open MvPolynomial
variable (G : B1 a b 1)
structure Families where
  A : ∀ j, Fin (sigmaA G 0 j) → Tail a b
  B : ∀ j, Fin (sigmaB G 0 j) → Tail a b
  posA : ∀ j, 1 ≤ j → j ≤ min a b → ∀ k, PosA G j (A j k)
  posB : ∀ j, 1 ≤ j → j ≤ min a b → ∀ k, PosB G j (B j k)
  indA : ∀ j, 1 ≤ j → j ≤ min a b → LinearIndependent (K a b) (fun k => (A j k).e j)
  indB : ∀ j, 1 ≤ j → j ≤ min a b → LinearIndependent (K a b) (fun k => (B j k).e j)
variable {G}

def firstA (a b j : ℕ) : Pred := fun x y s t =>
  x+j < a ∧ y+j ≤ b ∧ s < a ∧ t+1=b
def lastA (a b j i : ℕ) : Pred := fun x y s t =>
  x+i ≤ a ∧ y+j ≤ b ∧ s+1=a ∧ t<b

theorem PosA.split (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) :
    ∃ p ∈ span a b (firstA a b j), ∃ q ∈ span a b (lastA a b j i),
      T.e i = X 3 * p + q := by
  have h := z.kind i
  generalize T.e i = f at h ⊢
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x,y,s,t,⟨hy,hi⟩,rfl⟩ := m
    rcases hi with ⟨hx,hs,ht⟩|h
    · refine ⟨mono x y s (b-1),mono_mem (by unfold firstA;omega),0,Submodule.zero_mem _,?_⟩
      rw [show t=b-1+1 by omega,add_zero]
      simp only [mono,pow_succ];ring
    exact ⟨0,Submodule.zero_mem _,mono x y s t,mono_mem (by unfold lastA;omega),by rw [mul_zero,zero_add]⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    obtain ⟨u,hu,w,hw,rfl⟩ := k
    exact ⟨_,Submodule.add_mem _ hp hu,_,Submodule.add_mem _ hq hw,by ring⟩
  | smul c _ _ h =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    exact ⟨_,Submodule.smul_mem _ c hp,_,Submodule.smul_mem _ c hq,by rw [smul_add,mul_smul_comm]⟩

def PosA.p (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) := if i=0 ∨ j < i then 0 else (z.split hm i).choose
def PosA.q (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) := if j < i then 0 else (z.split hm i).choose_spec.2.choose

theorem PosA.parts (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) :
    z.p hm i ∈ span a b (firstA a b j) ∧ z.q hm i ∈ span a b (lastA a b j i) := by
  unfold p q
  constructor
  · split
    · exact Submodule.zero_mem _
    exact (z.split hm i).choose_spec.1
  split
  · exact Submodule.zero_mem _
  exact (z.split hm i).choose_spec.2.choose_spec.1

theorem PosA.combine (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) (hi : 0 < i) :
    T.e i = X 3 * z.p hm i + z.q hm i := by
  by_cases h : j < i
  · have eq := T.recurs i
    rw [z.high _ h,z.high _ (by omega),mul_zero,add_zero] at eq
    simp [p,q,h,←eq]
  simp only [p,q,if_neg h,if_neg (show ¬(i=0 ∨ j < i) by omega)]
  exact (z.split hm i).choose_spec.2.choose_spec.2

def PosA.shift (z : PosA G j T) (hm : 1 ≤ b) : Tail a b where
  e i := X 2 * z.q hm (i+1) + z.p hm i
  r i := X 2 * T.r (i+1) + z.p hm i
  recurs i := by rw [T.recurs (i+1),z.combine hm _ (by omega)];unfold v;ring
  finite := ⟨j+1,fun i hi => by simp [z.high (i+1) (by omega),p,show j < i by omega]⟩

theorem PosA.shift_zero (z : PosA G j T) (hm : 1 ≤ b) :
    (z.shift hm).r 0 = X 2 * T.r 1 := by simp [shift,p]

theorem PosA.shift_at (z : PosA G j T) (hm : 1 ≤ b) (hi : 0 < i) :
    X 3 * (z.shift hm).r i = T.r i + z.q hm i := by
  rw [T.recurs i,z.combine hm _ hi,add_right_comm (_ + _) _ (z.q hm i),
    add_assoc (_ * z.p hm i),CharTwo.add_self_eq_zero,add_zero]
  unfold shift v;dsimp;ring

#print axioms PosA.shift_at


def firstB (a b j : ℕ) : Pred := fun x y s t =>
  y+j < b ∧ x+j ≤ a ∧ t < b ∧ s+1=a
def lastB (a b j i : ℕ) : Pred := fun x y s t =>
  y+i ≤ b ∧ x+j ≤ a ∧ t+1=b ∧ s<a

theorem PosB.split (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) :
    ∃ p ∈ span a b (firstB a b j), ∃ q ∈ span a b (lastB a b j i),
      T.e i = X 2 * p + q := by
  have h := z.kind i
  generalize T.e i = f at h ⊢
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x,y,s,t,⟨hy,hi⟩,rfl⟩ := m
    rcases hi with ⟨hx,hs,ht⟩|h
    · refine ⟨mono x y (a-1) t,mono_mem (by unfold firstB;omega),0,Submodule.zero_mem _,?_⟩
      rw [show s=a-1+1 by omega,add_zero]
      simp only [mono,pow_succ];ring
    exact ⟨0,Submodule.zero_mem _,mono x y s t,mono_mem (by unfold lastB;omega),by rw [mul_zero,zero_add]⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    obtain ⟨u,hu,w,hw,rfl⟩ := k
    exact ⟨_,Submodule.add_mem _ hp hu,_,Submodule.add_mem _ hq hw,by ring⟩
  | smul c _ _ h =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    exact ⟨_,Submodule.smul_mem _ c hp,_,Submodule.smul_mem _ c hq,by rw [smul_add,mul_smul_comm]⟩

def PosB.p (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) := if i=0 ∨ j < i then 0 else (z.split hm i).choose
def PosB.q (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) := if j < i then 0 else (z.split hm i).choose_spec.2.choose

theorem PosB.parts (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) :
    z.p hm i ∈ span a b (firstB a b j) ∧ z.q hm i ∈ span a b (lastB a b j i) := by
  unfold p q
  constructor
  · split
    · exact Submodule.zero_mem _
    exact (z.split hm i).choose_spec.1
  split
  · exact Submodule.zero_mem _
  exact (z.split hm i).choose_spec.2.choose_spec.1

theorem PosB.combine (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) (hi : 0 < i) :
    T.e i = X 2 * z.p hm i + z.q hm i := by
  by_cases h : j < i
  · have eq := T.recurs i
    rw [z.high _ h,z.high _ (by omega),mul_zero,add_zero] at eq
    simp [p,q,h,←eq]
  simp only [p,q,if_neg h,if_neg (show ¬(i=0 ∨ j < i) by omega)]
  exact (z.split hm i).choose_spec.2.choose_spec.2

def PosB.shift (z : PosB G j T) (hm : 1 ≤ a) : Tail a b where
  e i := X 3 * z.q hm (i+1) + z.p hm i
  r i := X 3 * T.r (i+1) + z.p hm i
  recurs i := by rw [T.recurs (i+1),z.combine hm _ (by omega)];unfold v;ring
  finite := ⟨j+1,fun i hi => by simp [z.high (i+1) (by omega),p,show j < i by omega]⟩

theorem PosB.shift_zero (z : PosB G j T) (hm : 1 ≤ a) :
    (z.shift hm).r 0 = X 3 * T.r 1 := by simp [shift,p]

theorem PosB.shift_at (z : PosB G j T) (hm : 1 ≤ a) (hi : 0 < i) :
    X 2 * (z.shift hm).r i = T.r i + z.q hm i := by
  rw [T.recurs i,z.combine hm _ hi,add_right_comm (_ + _) _ (z.q hm i),
    add_assoc (_ * z.p hm i),CharTwo.add_self_eq_zero,add_zero]
  unfold shift v;dsimp;ring

#print axioms PosB.shift_at

end
end Harborth.TwoOdd47
