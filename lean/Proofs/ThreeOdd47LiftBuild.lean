import ThreeOdd47LiftPath
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def makeTail (E : ℕ → Poly a b) (j : ℕ) : Tail a b where
  e i := if i ≤ j then E (j-i) else 0
  r i := if i ≤ j then convolution E (j-i) else 0
  recurs i := by
    by_cases h : i<j
    · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),
        show j-i = (j-(i+1))+1 by omega,convolution]
    by_cases h' : i=j
    · subst i;simp [convolution]
    simp [show ¬ i ≤ j by omega,show ¬ i+1 ≤ j by omega]
  finite := ⟨j+1,fun i hi => if_neg (by omega)⟩

lemma getTail (N : ℕ → Poly a b) (L : Poly a b) (kind : ℕ → Pred)
    (h : ∀ n, n ≤ j → ∃ E ∈ span a b (kind (j-n)), N n = L*E) :
    ∃ T : Tail a b, (∀ i, j < i → T.r i = 0) ∧
      (∀ i, T.e i ∈ span a b (kind i)) ∧ (∀ i, i ≤ j → convolution N (j-i) = L*T.r i) ∧
      N 0 = L*T.e j := by
  choose! E he hz using h
  have e (n) (hn : n ≤ j) : convolution N n = L * convolution E n := by
    induction n with
    | zero => exact hz 0 hn
    | succ n ih =>
      rw [convolution,convolution,ih (by omega),hz _ hn]
      ring
  refine ⟨makeTail E j,fun i hi => if_neg (by omega),?_,?_,?_⟩
  · intro i
    by_cases hi : i ≤ j
    · simpa [makeTail,hi,Nat.sub_sub_self hi] using he (j-i) (by omega)
    simp [makeTail,hi]
  · intro i hi
    simpa [makeTail,hi] using e (j-i) (by omega)
  simpa [makeTail] using hz 0 (by omega)

lemma repr_lim {S0 : Submodule (Ext a b) (Vect a b l m)} {n : ℕ}
    {u : SpecVec a b l m} (h : u ∈ reduced n (fun i => i.2.2.val) S0) :
    ∃ f ∈ S0, ∃ P, Normalized n f P ∧ (∀ i, (P i).coeff 0 = u i) := by
  obtain ⟨g,⟨f,hf,eq⟩,c⟩ := h
  exact ⟨f,hf,g,fun i => (congrFun eq i).symm,c⟩
#print axioms getTail
lemma coeffA (P : Coeff a b l m) (n : ℕ) (p q : Grid a b) :
    (gridA P p q).coeff n = atPair p q (H_A P n) := by
  simp only [gridA,H_A,topA,map_sum,map_smul,smul_eq_mul,Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C]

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
  refine ⟨T,⟨⟨ht,hk,adjust (H_A P) C,convolution (adjust (H_A P) C),
    rfl,fun _ => rfl,htail,hs,hd,?_⟩⟩,?_⟩
  · intro n D hD d
    exact extract_adjust _ _ (coeffA P) hC (span_mono (by unfold boxA;intros;omega) hD)
      (ratA hn hf ja _ hD d) n
  have zero : H_A P 0 = topA u := by simp only [H_A,topA,hu]
  rw [← he,adjust,zero,add_comm (topA u),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact hC 0
#print axioms buildA

lemma coeffB (P : Coeff a b l m) (n : ℕ) (p q : Grid a b) :
    (gridB P p q).coeff n = atPair p q (H_B P n) := by
  simp only [gridB,H_B,topB,map_sum,map_smul,smul_eq_mul,Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C]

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
  refine ⟨T,⟨⟨ht,hk,adjust (H_B P) C,convolution (adjust (H_B P) C),
    rfl,fun _ => rfl,htail,hs,hd,?_⟩⟩,?_⟩
  · intro n D hD d
    exact extract_adjust _ _ (coeffB P) hC (span_mono (by unfold boxB;intros;omega) hD)
      (ratB hn hf jb _ hD d) n
  have zero : H_B P 0 = topB u := by simp only [H_B,topB,hu]
  rw [← he,adjust,zero,add_comm (topB u),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact hC 0
#print axioms buildB
