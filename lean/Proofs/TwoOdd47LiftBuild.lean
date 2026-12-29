import TwoOdd47LiftPrim
import TwoOdd47LiftPath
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

open Harborth.ThreeOdd47.Slot.Lim (adjust repr_lim getTail extract_adjust coeffA coeffB H_A H_B lastA_zero lastB_zero)
theorem buildA (G : B1 a b 1) (ha : 2 ≤ a) (div : DivideA a b) : BuildA G := by
  intro j hj ja u hu
  obtain ⟨f,hf,P,hn,hu⟩ := repr_lim hu
  have hh (n) : H_A P n ∈ span a b (InputA a b j n) := by
    apply Submodule.sum_mem;intro i _
    apply Submodule.smul_mem
    apply mono_mem
    unfold InputA S Tm
    omega
  obtain ⟨C,hC,hs,hd,h⟩ := pathA ha hj ja div _ hh (fun n p q => lastA_zero hf.1 hn p q n)
  obtain ⟨T,ht,hk,htail,he⟩ := getTail _ _ (kindA a b j) h
  refine ⟨T,⟨⟨ht,hk,adjust (H_A P) C,Lim.convolution (adjust (H_A P) C),
    rfl,fun _ => rfl,htail,hs,hd,?_,?_⟩⟩,?_⟩
  · intro n D hD d
    exact extract_adjust _ _ (coeffA P) hC (span_mono (by unfold box;intros;omega) hD)
      (ratA hn hf ja _ hD d) n
  · intro e g k he' hg hk'
    rw [← he,adjust,add_mul,map_add,primaryA hn hf hj ja he' hg hk',zero_add]
    exact free_target G (span_mul (hC 0)
      (mono_mem (P:=fun _ _ s t => s ≤ a ∧ t ≤ b) (by omega)) (by unfold inside;intros;omega))
  have zero : H_A P 0 = topA u := by simp only [H_A,topA,hu]
  rw [← he,adjust,zero,add_comm (topA u),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact hC 0
#print axioms buildA
theorem buildB (G : B1 a b 1) (hb : 2 ≤ b) (div : DivideB a b) : BuildB G := by
  intro j hj jb u hu
  obtain ⟨f,hf,P,hn,hu⟩ := repr_lim hu
  have hh (n) : H_B P n ∈ span a b (InputB a b j n) := by
    apply Submodule.sum_mem;intro i _
    apply Submodule.smul_mem
    apply mono_mem
    unfold InputB S Tm
    omega
  obtain ⟨C,hC,hs,hd,h⟩ := pathB hb hj jb div _ hh (fun n p q => lastB_zero hf.1 hn p q n)
  obtain ⟨T,ht,hk,htail,he⟩ := getTail _ _ (kindB a b j) h
  refine ⟨T,⟨⟨ht,hk,adjust (H_B P) C,Lim.convolution (adjust (H_B P) C),
    rfl,fun _ => rfl,htail,hs,hd,?_,?_⟩⟩,?_⟩
  · intro n D hD d
    exact extract_adjust _ _ (coeffB P) hC (span_mono (by unfold box;intros;omega) hD)
      (ratB hn hf jb _ hD d) n
  · intro e g k he' hg hk'
    rw [← he,adjust,add_mul,map_add,primaryB hn hf hj jb he' hg hk',zero_add]
    exact free_target G (span_mul (hC 0)
      (mono_mem (P:=fun _ _ s t => s ≤ a ∧ t ≤ b) (by omega)) (by unfold inside;intros;omega))
  have zero : H_B P 0 = topB u := by simp only [H_B,topB,hu]
  rw [← he,adjust,zero,add_comm (topB u),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact hC 0
#print axioms buildB

