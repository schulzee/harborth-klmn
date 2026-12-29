import TwoOdd47LiftGoal
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial
open Harborth.ThreeOdd47.Slot.Lim (edgeA edgeB edgeA_xi edgeB_eta eval_edgeA eval_edgeB
  interpA interpB lowA lowB pureA pureB span_split)
variable {n : ℕ}
def RimA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ y+j≤b ∧ s<a ∧ t<b ∧ (n ≤ j → s+1=a ∧ x+j ≤ a+1+n)

def InputA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ y+j≤b ∧ s≤a ∧ t≤b ∧ (n ≤ j → ((t=b ∧ s<a ∧ x+j≤a) ∨ (s=a ∧ x+j≤a+n)))

def NextA (a b j n : ℕ) : Pred := fun x y s t =>
  x ≤ a+1 ∧ x+j ≤ a+1+n ∧ y+j ≤ b ∧ s ≤ a ∧ t ≤ b

lemma shiftRimA (ha : 2 ≤ a) (hn : n ≤ j) {D : Poly a b}
    (h : D ∈ span a b (fun x y s t => x+j≤a+n ∧ y+j≤b ∧ s=a ∧ t<b)) :
    ∃ C ∈ span a b (RimA a b j n), ∃ E ∈ span a b (kindA a b j (j-n)),
      D+C = xi*E := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨he,hg,hs,hd⟩,rfl⟩ := h
    subst h
    refine ⟨mono (e+1) g (a-1) d,mono_mem (by unfold RimA;omega),
      mono e g (a-1) d,mono_mem (by unfold kindA;omega),?_⟩
    rw [show xi = (mono 1 0 0 0 : Poly a b) + mono 0 0 1 0 by simp [xi,mono],
      add_mul,mono_mul,mono_mul]
    simp only [zero_add,show 1+(a-1)=a by omega,add_comm 1 e]
    rw [add_comm]

  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ i k =>
    obtain ⟨A,hA,E,hE,e⟩ := i
    obtain ⟨B,hB,F,hF,f⟩ := k
    exact ⟨_,Submodule.add_mem _ hA hB,_,Submodule.add_mem _ hE hF,
      by rw [mul_add,← e,← f];ring⟩
  | smul r _ _ i =>
    obtain ⟨A,hA,E,hE,e⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hA,_,Submodule.smul_mem _ r hE,
      by rw [← smul_add,e,mul_smul_comm]⟩

lemma stepA (ha : 2 ≤ a) (hj : 1 ≤ j) (ja : j ≤ a) (div : DivideA a b)
    {D : Poly a b} (h : D ∈ span a b (InputA a b j n))
    (z : ∀ p q, (edgeA p q D).coeff b = 0) :
    ∃ C ∈ span a b (RimA a b j n), (∀ p q, edgeA p q D = edgeA p q C) ∧
      (n ≤ j → ∃ E ∈ span a b (kindA a b j (j-n)), D+C = xi*E) := by
  obtain ⟨A,hA,B,hB,rfl⟩ := span_split (P:=fun x y s t => InputA a b j n x y s t ∧ t=b)
    (Q:=fun x y s t => InputA a b j n x y s t ∧ t<b)
    (span_mono (by unfold InputA;intros;omega) h)
  have ez (p : O a) (q : O b) : edgeA p q A = 0 := by
    have k := z p q
    rw [map_add,coeff_add,lowA (span_mono (fun _ _ _ _ h => h.2) hB),add_zero] at k
    rw [pureA (span_mono (fun _ _ _ _ h => h.2) hA),k,map_zero,zero_mul]
  by_cases hn : n ≤ j
  · have hm : A ∈ span a b (fun x y s t => y+j≤b ∧ t=b ∧
        ((s<a ∧ x+j≤a) ∨ (s=a ∧ x≤a))) := by
      refine span_mono ?_ hA
      unfold InputA;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega
    obtain ⟨U,hU,eu⟩ := div j hj ja A hm (by intro p q t;rw [eval_edgeA,ez,eval_zero])
    obtain ⟨C,hC,E,hE,e⟩ := shiftRimA ha hn (D:=B) (span_mono (by
      unfold InputA;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega) hB)
    refine ⟨C,hC,?_,fun _ => ⟨U+E,Submodule.add_mem _ (span_mono ?_ hU) hE,?_⟩⟩
    · intro p q
      rw [map_add,ez,zero_add]
      apply CharTwo.add_eq_zero.mp
      rw [← map_add,e,map_mul,edgeA_xi,zero_mul]
    · unfold kindA;intros;omega
    rw [add_assoc,e,eu,mul_add]
  obtain ⟨C,hC,e⟩ := interpA (j:=j-1) ha (D:=B) (span_mono (by unfold InputA;intros;omega) hB)
  exact ⟨C,span_mono (by unfold RimA;intros;omega) hC,
    fun p q => by rw [map_add,ez,zero_add,e],fun l => (hn l).elim⟩
#print axioms stepA
def RimB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ x+j≤a ∧ t<b ∧ s<a ∧ (n ≤ j → t+1=b ∧ y+j ≤ b+1+n)

def InputB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ x+j≤a ∧ t≤b ∧ s≤a ∧ (n ≤ j → ((s=a ∧ t<b ∧ y+j≤b) ∨ (t=b ∧ y+j≤b+n)))

def NextB (a b j n : ℕ) : Pred := fun x y s t =>
  y ≤ b+1 ∧ y+j ≤ b+1+n ∧ x+j ≤ a ∧ t ≤ b ∧ s ≤ a

lemma shiftRimB (hb : 2 ≤ b) (hn : n ≤ j) {D : Poly a b}
    (h : D ∈ span a b (fun x y s t => y+j≤b+n ∧ x+j≤a ∧ t=b ∧ s<a)) :
    ∃ C ∈ span a b (RimB a b j n), ∃ E ∈ span a b (kindB a b j (j-n)),
      D+C = eta*E := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨he,hg,hd,hs⟩,rfl⟩ := h
    subst d
    refine ⟨mono e (g+1) h (b-1),mono_mem (by unfold RimB;omega),
      mono e g h (b-1),mono_mem (by unfold kindB;omega),?_⟩
    rw [show eta = (mono 0 1 0 0 : Poly a b) + mono 0 0 0 1 by simp [Slot.eta,mono],
      add_mul,mono_mul,mono_mul]
    simp only [zero_add,show 1+(b-1)=b by omega,add_comm 1 g]
    rw [add_comm]

  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  | add y x _ _ i k =>
    obtain ⟨A,hU1,E,hE,e⟩ := i
    obtain ⟨B,hB,F,hF,f⟩ := k
    exact ⟨_,Submodule.add_mem _ hU1 hB,_,Submodule.add_mem _ hE hF,
      by rw [mul_add,← e,← f];ring⟩
  | smul r _ _ i =>
    obtain ⟨A,hU1,E,hE,e⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hU1,_,Submodule.smul_mem _ r hE,
      by rw [← smul_add,e,mul_smul_comm]⟩

lemma stepB (hb : 2 ≤ b) (hj : 1 ≤ j) (jb : j ≤ b) (div : DivideB a b)
    {D : Poly a b} (h : D ∈ span a b (InputB a b j n))
    (z : ∀ p q, (edgeB p q D).coeff a = 0) :
    ∃ C ∈ span a b (RimB a b j n), (∀ p q, edgeB p q D = edgeB p q C) ∧
      (n ≤ j → ∃ E ∈ span a b (kindB a b j (j-n)), D+C = eta*E) := by
  obtain ⟨A,hU1,B,hB,rfl⟩ := span_split (P:=fun x y s t => InputB a b j n x y s t ∧ s=a)
    (Q:=fun x y s t => InputB a b j n x y s t ∧ s<a)
    (span_mono (by unfold InputB;intros;omega) h)
  have ez (p : O a) (q : O b) : edgeB p q A = 0 := by
    have k := z p q
    rw [map_add,coeff_add,lowB (span_mono (fun _ _ _ _ h => h.2) hB),add_zero] at k
    rw [pureB (span_mono (fun _ _ _ _ h => h.2) hU1),k,map_zero,zero_mul]
  by_cases hn : n ≤ j
  · have hm : A ∈ span a b (fun x y s t => x+j≤a ∧ s=a ∧
        ((t<b ∧ y+j≤b) ∨ (t=b ∧ y≤b))) := by
      refine span_mono ?_ hU1
      unfold InputB;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega
    obtain ⟨U,hU,eu⟩ := div j hj jb A hm (by intro p q s;rw [eval_edgeB,ez,eval_zero])
    obtain ⟨C,hC,E,hE,e⟩ := shiftRimB hb hn (D:=B) (span_mono (by
      unfold InputB;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega) hB)
    refine ⟨C,hC,?_,fun _ => ⟨U+E,Submodule.add_mem _ (span_mono ?_ hU) hE,?_⟩⟩
    · intro p q
      rw [map_add,ez,zero_add]
      apply CharTwo.add_eq_zero.mp
      rw [← map_add,e,map_mul,edgeB_eta,zero_mul]
    · unfold kindB;intros;omega
    rw [add_assoc,e,eu,mul_add]
  obtain ⟨C,hC,e⟩ := interpB (j:=j-1) hb (D:=B) (span_mono (by unfold InputB;intros;omega) hB)
  exact ⟨C,span_mono (by unfold RimB;intros;omega) hC,
    fun p q => by rw [map_add,ez,zero_add,e],fun l => (hn l).elim⟩
#print axioms stepB

