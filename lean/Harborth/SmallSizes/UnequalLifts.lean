import Harborth.OneGrid.OddSpace.Zero
import Harborth.OneGrid.OddSpace.LiftBuild
import Harborth.OneGrid.OddSpace.Tagged

/-!
# Small sizes: lifts for an odd grid with unequal half-sizes at least one
The lift construction of the first space for positive half-sizes. Paper: Sections `sec:small`, `sec:W1`.
-/

namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial

lemma interpAPos (ha : 1 ≤ a) {D : Poly a b}
    (h : D ∈ span a b (fun _ y _ t => y+j < b ∧ t<b)) :
    ∃ R ∈ span a b (fun x y s t => x≤a+1 ∧ y+j < b ∧ s<a ∧ t<b),
      ∀ p q, edgeA p q D = edgeA p q R := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨hg,hd⟩,rfl⟩ := h
    obtain ⟨c,hc⟩ := vals (xin (a:=a) (h:=b)) (fun p => x p ^ e * x p ^ h)
    refine ⟨∑ i, c i • mono (min i.val (a+1)) g (i.val-(a+1)) d, ?_, ?_⟩
    · apply Submodule.sum_mem;intro i _
      exact Submodule.smul_mem _ _ (mono_mem (by have h : i.val < 2*a+1 := i.isLt;omega))
    intro p q
    rw [edgeA_mono,show x p^e * y q^g * x p^h = (x p^e * x p^h) * y q^g by ring,hc p]
    simp only [sum_mul,map_sum,map_smul,edgeA_mono]
    apply sum_congr rfl;intro i _
    simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow]
    have ep := pow_add (C (x (h:=b) p)) (min i.val (a+1)) (i.val-(a+1))
    rw [show min i.val (a+1) + (i.val-(a+1)) = i.val by omega] at ep
    rw [ep];ring
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  | add _ _ _ _ i k =>
    obtain ⟨A,hA,a⟩ := i
    obtain ⟨B,hB,b⟩ := k
    exact ⟨_,Submodule.add_mem _ hA hB,fun p q => by rw [map_add,map_add,a,b]⟩
  | smul r _ _ i =>
    obtain ⟨A,hA,a⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hA,fun p q => by rw [map_smul,map_smul,a]⟩

lemma interpBPos (hb : 1 ≤ b) {D : Poly a b}
    (h : D ∈ span a b (fun x _ s _ => x+j < a ∧ s<a)) :
    ∃ R ∈ span a b (fun x y s t => y≤b+1 ∧ x+j < a ∧ t<b ∧ s<a),
      ∀ p q, edgeB p q D = edgeB p q R := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨hg,hd⟩,rfl⟩ := h
    obtain ⟨c,hc⟩ := vals (yin (a:=a) (h:=b)) (fun q => y q ^ g * y q ^ d)
    refine ⟨∑ i, c i • mono e (min i.val (b+1)) h (i.val-(b+1)), ?_, ?_⟩
    · apply Submodule.sum_mem;intro i _
      exact Submodule.smul_mem _ _ (mono_mem (by have h : i.val < 2*b+1 := i.isLt;omega))
    intro p q
    rw [edgeB_mono,show x p^e * y q^g * y q^d = (y q^g * y q^d) * x p^e by ring,hc q]
    simp only [sum_mul,map_sum,map_smul,edgeB_mono]
    apply sum_congr rfl;intro i _
    simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow]
    have ep := pow_add (C (y (a:=a) q)) (min i.val (b+1)) (i.val-(b+1))
    rw [show min i.val (b+1) + (i.val-(b+1)) = i.val by omega] at ep
    rw [ep];ring
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  | add _ _ _ _ i k =>
    obtain ⟨A,hA,a⟩ := i
    obtain ⟨B,hB,b⟩ := k
    exact ⟨_,Submodule.add_mem _ hA hB,fun p q => by rw [map_add,map_add,a,b]⟩
  | smul r _ _ i =>
    obtain ⟨A,hA,a⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hA,fun p q => by rw [map_smul,map_smul,a]⟩

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial
variable {n : ℕ}

lemma shiftRimAPos (ha : 1 ≤ a) (hn : n ≤ j) {D : Poly a b}
    (h : D ∈ span a b (fun x y s t => x+j≤a+n ∧ y+j<b ∧ s=a ∧ t<b)) :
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

lemma shiftRimBPos (hb : 1 ≤ b) (hn : n ≤ j) {D : Poly a b}
    (h : D ∈ span a b (fun x y s t => y+j≤b+n ∧ x+j<a ∧ t=b ∧ s<a)) :
    ∃ C ∈ span a b (RimB a b j n), ∃ E ∈ span a b (kindB a b j (j-n)),
      D+C = eta*E := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨he,hg,hd,hs⟩,rfl⟩ := h
    subst d
    refine ⟨mono e (g+1) h (b-1),mono_mem (by unfold RimB;omega),
      mono e g h (b-1),mono_mem (by unfold kindB;omega),?_⟩
    rw [show eta = (mono 0 1 0 0 : Poly a b) + mono 0 0 0 1 by simp [eta,mono],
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

lemma stepAPos (ha : 1 ≤ a) (hj : 1 ≤ j) (ja : j ≤ a) (div : DivideA a b)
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
  · have hm : A ∈ span a b (fun x y s t => y+j<b ∧ t=b ∧
        ((s<a ∧ x+j≤a) ∨ (s=a ∧ x≤a))) := by
      refine span_mono ?_ hA
      unfold InputA;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega
    obtain ⟨U,hU,eu⟩ := div j hj ja A hm (by intro p q t;rw [eval_edgeA,ez,eval_zero])
    obtain ⟨C,hC,E,hE,e⟩ := shiftRimAPos ha hn (D:=B) (span_mono (by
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
  obtain ⟨C,hC,e⟩ := interpAPos (j:=j) ha (D:=B) (span_mono (by unfold InputA;intros;omega) hB)
  exact ⟨C,span_mono (by unfold RimA;intros;omega) hC,
    fun p q => by rw [map_add,ez,zero_add,e],fun l => (hn l).elim⟩

lemma stepBPos (hb : 1 ≤ b) (hj : 1 ≤ j) (jb : j ≤ b) (div : DivideB a b)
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
  · have hm : A ∈ span a b (fun x y s t => x+j<a ∧ s=a ∧
        ((t<b ∧ y+j≤b) ∨ (t=b ∧ y≤b))) := by
      refine span_mono ?_ hU1
      unfold InputB;intro x y s t h
      have h' := h.1.2.2.2.2 hn
      omega
    obtain ⟨U,hU,eu⟩ := div j hj jb A hm (by intro p q s;rw [eval_edgeB,ez,eval_zero])
    obtain ⟨C,hC,E,hE,e⟩ := shiftRimBPos hb hn (D:=B) (span_mono (by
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
  obtain ⟨C,hC,e⟩ := interpBPos (j:=j) hb (D:=B) (span_mono (by unfold InputB;intros;omega) hB)
  exact ⟨C,span_mono (by unfold RimB;intros;omega) hC,
    fun p q => by rw [map_add,ez,zero_add,e],fun l => (hn l).elim⟩

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

variable {n : ℕ}

lemma pathAPos (ha : 1 ≤ a) (hj : 1 ≤ j) (ja : j ≤ a) (div : DivideA a b)
    (H : ℕ → Poly a b)
    (hH : ∀ n, H n ∈ span a b (InputA a b j n))
    (z : ∀ n p q, (edgeA p q (convolution H n)).coeff b = 0) :
    ∃ C : ℕ → Poly a b, (∀ n, C n ∈ span a b (inside a b)) ∧
      (∀ n, adjust H C n ∈ span a b (NextA a b j n)) ∧ (∀ n, diagA (adjust H C n)) ∧
      ∀ n, n ≤ j → ∃ E ∈ span a b (kindA a b j (j-n)), adjust H C n = xi*E := by
  let I := fun n c => c ∈ span a b (RimA a b j n) ∧
    ∀ p q, edgeA p q (convolution H n) = edgeA p q c
  let P := fun n c d => before H n c ∈ span a b (InputA a b j n) ∧
    (∀ p q, edgeA p q (before H n c) = edgeA p q d) ∧
    (n ≤ j → ∃ E ∈ span a b (kindA a b j (j-n)), before H n c + d = xi*E)
  have go (n c) (h : before H n c ∈ span a b (InputA a b j n))
      (e : ∀ p q, edgeA p q (convolution H n) = edgeA p q (before H n c)) :
      ∃ d, I n d ∧ P n c d := by
    obtain ⟨d,hd,eq,ke⟩ := stepAPos ha hj ja div h (by intro p q;rw [← e,z])
    exact ⟨d,⟨hd,fun p q => (e p q).trans (eq p q)⟩,h,eq,ke⟩
  have init : ∃ d, I 0 d ∧ P 0 0 d :=
    go 0 0 (by simpa [before] using hH 0) (by intros;simp [before,convolution])
  have step (n c) (h : I n c) : ∃ d, I (n+1) d ∧ P (n+1) c d := by
    apply go
    · refine Submodule.add_mem _ (hH _) ?_
      have hv : (v : Poly a b) ∈ span a b (fun x y s t => x=0 ∧ y=0 ∧ s=1 ∧ t=1) := by
        rw [show v = (mono 0 0 1 1 : Poly a b) by simp [v,mono]]
        exact mono_mem (by simp)
      refine span_mul hv h.1 ?_
      unfold RimA InputA
      intro x y s t u w k r h1 h2
      refine ⟨by omega,by omega,by omega,by omega,fun hn => ?_⟩
      have := h2.2.2.2.2 (by omega)
      omega
    intro p q
    rw [before,convolution,map_add,map_add,map_mul,map_mul,h.2]
  obtain ⟨C,hC,i,s⟩ := path I P 0 init step
  have prop (n) : P n (if n=0 then 0 else C (n-1)) (C n) := by
    cases n with
    | zero => exact i
    | succ n => exact s n
  refine ⟨C,fun n => span_mono (by unfold RimA inside;intros;omega) (hC n).1,?_,?_,?_⟩
  · intro n
    rw [ad_before H C n _ rfl]
    apply Submodule.add_mem
    · refine span_mono ?_ (prop n).1
      unfold InputA NextA;intro x y s t h
      by_cases hn : n ≤ j
      · have := h.2.2.2.2 hn;omega
      omega
    refine span_mono ?_ (hC n).1
    unfold RimA NextA;intro x y s t h
    by_cases hn : n ≤ j
    · have := h.2.2.2.2 hn;omega
    omega
  · intro n p q t
    rw [eval_edgeA,ad_before H C n _ rfl,map_add,(prop n).2.1,CharTwo.add_self_eq_zero,
      Polynomial.eval_zero]
  intro n hn
  rw [ad_before H C n _ rfl]
  exact (prop n).2.2 hn

lemma pathBPos (hb : 1 ≤ b) (hj : 1 ≤ j) (jb : j ≤ b) (div : DivideB a b)
    (H : ℕ → Poly a b)
    (hH : ∀ n, H n ∈ span a b (InputB a b j n))
    (z : ∀ n p q, (edgeB p q (convolution H n)).coeff a = 0) :
    ∃ C : ℕ → Poly a b, (∀ n, C n ∈ span a b (inside a b)) ∧
      (∀ n, adjust H C n ∈ span a b (NextB a b j n)) ∧ (∀ n, diagB (adjust H C n)) ∧
      ∀ n, n ≤ j → ∃ E ∈ span a b (kindB a b j (j-n)), adjust H C n = eta*E := by
  let I := fun n c => c ∈ span a b (RimB a b j n) ∧
    ∀ p q, edgeB p q (convolution H n) = edgeB p q c
  let P := fun n c d => before H n c ∈ span a b (InputB a b j n) ∧
    (∀ p q, edgeB p q (before H n c) = edgeB p q d) ∧
    (n ≤ j → ∃ E ∈ span a b (kindB a b j (j-n)), before H n c + d = eta*E)
  have go (n c) (h : before H n c ∈ span a b (InputB a b j n))
      (e : ∀ p q, edgeB p q (convolution H n) = edgeB p q (before H n c)) :
      ∃ d, I n d ∧ P n c d := by
    obtain ⟨d,hd,eq,ke⟩ := stepBPos hb hj jb div h (by intro p q;rw [← e,z])
    exact ⟨d,⟨hd,fun p q => (e p q).trans (eq p q)⟩,h,eq,ke⟩
  have init : ∃ d, I 0 d ∧ P 0 0 d :=
    go 0 0 (by simpa [before] using hH 0) (by intros;simp [before,convolution])
  have step (n c) (h : I n c) : ∃ d, I (n+1) d ∧ P (n+1) c d := by
    apply go
    · refine Submodule.add_mem _ (hH _) ?_
      have hv : (v : Poly a b) ∈ span a b (fun x y s t => y=0 ∧ x=0 ∧ t=1 ∧ s=1) := by
        rw [show v = (mono 0 0 1 1 : Poly a b) by simp [v,mono]]
        exact mono_mem (by simp)
      refine span_mul hv h.1 ?_
      unfold RimB InputB
      intro x y s t u w k r h1 h2
      refine ⟨by omega,by omega,by omega,by omega,fun hn => ?_⟩
      have := h2.2.2.2.2 (by omega)
      omega
    intro p q
    rw [before,convolution,map_add,map_add,map_mul,map_mul,h.2]
  obtain ⟨C,hC,i,t⟩ := path I P 0 init step
  have prop (n) : P n (if n=0 then 0 else C (n-1)) (C n) := by
    cases n with
    | zero => exact i
    | succ n => exact t n
  refine ⟨C,fun n => span_mono (by unfold RimB inside;intros;omega) (hC n).1,?_,?_,?_⟩
  · intro n
    rw [ad_before H C n _ rfl]
    apply Submodule.add_mem
    · refine span_mono ?_ (prop n).1
      unfold InputB NextB;intro x y s t h
      by_cases hn : n ≤ j
      · have := h.2.2.2.2 hn;omega
      omega
    refine span_mono ?_ (hC n).1
    unfold RimB NextB;intro x y s t h
    by_cases hn : n ≤ j
    · have := h.2.2.2.2 hn;omega
    omega
  · intro n p q s
    rw [eval_edgeB,ad_before H C n _ rfl,map_add,(prop n).2.1,CharTwo.add_self_eq_zero,
      Polynomial.eval_zero]
  intro n hn
  rw [ad_before H C n _ rfl]
  exact (prop n).2.2 hn

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

theorem buildAPos (G : B1 a b 1) (ha : 1 ≤ a) (div : DivideA a b) : BuildA G := by
  intro j hj ja u hu
  obtain ⟨f,hf,P,hn,hu⟩ := repr_lim hu
  have hh (n) : H_A P n ∈ span a b (InputA a b j n) := by
    apply Submodule.sum_mem;intro i _
    apply Submodule.smul_mem
    apply mono_mem
    unfold InputA S Tm
    omega
  obtain ⟨C,hC,hs,hd,h⟩ := pathAPos ha hj ja div _ hh (fun n p q => lastA_zero hf.1 hn p q n)
  obtain ⟨T,ht,hk,htail,he⟩ := getTail _ _ (kindA a b j) h
  refine ⟨T,⟨⟨ht,hk,adjust (H_A P) C,convolution (adjust (H_A P) C),
    rfl,fun _ => rfl,htail,hs,hd,?_⟩⟩,?_⟩
  · intro n D hD d
    exact extract_adjust _ _ (coeffA P) hC (span_mono (by unfold boxA;intros;omega) hD)
      (ratA hn hf ja _ hD d) n
  have zero : H_A P 0 = topA u := by simp only [H_A,topA,hu]
  rw [← he,adjust,zero,add_comm (topA u),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact hC 0

theorem buildBPos (G : B1 a b 1) (hb : 1 ≤ b) (div : DivideB a b) : BuildB G := by
  intro j hj jb u hu
  obtain ⟨f,hf,P,hn,hu⟩ := repr_lim hu
  have hh (n) : H_B P n ∈ span a b (InputB a b j n) := by
    apply Submodule.sum_mem;intro i _
    apply Submodule.smul_mem
    apply mono_mem
    unfold InputB S Tm
    omega
  obtain ⟨C,hC,hs,hd,h⟩ := pathBPos hb hj jb div _ hh (fun n p q => lastB_zero hf.1 hn p q n)
  obtain ⟨T,ht,hk,htail,he⟩ := getTail _ _ (kindB a b j) h
  refine ⟨T,⟨⟨ht,hk,adjust (H_B P) C,convolution (adjust (H_B P) C),
    rfl,fun _ => rfl,htail,hs,hd,?_⟩⟩,?_⟩
  · intro n D hD d
    exact extract_adjust _ _ (coeffB P) hC (span_mono (by unfold boxB;intros;omega) hD)
      (ratB hn hf jb _ hD d) n
  have zero : H_B P 0 = topB u := by simp only [H_B,topB,hu]
  rw [← he,adjust,zero,add_comm (topB u),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact hC 0

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

theorem divideAPos (_ha : 1 ≤ a) (_hb : 1 ≤ b) : DivideA a b := by
  intro j hj hj' D hd diag
  refine projected_clear (E:=xi) (R:=remA) (projected_span hd ?_)
    (fun p => diag p.1 p.2 p.2)
    (fun p => by simp [atPair,xi,CharTwo.add_self_eq_zero])
    (fun p => y p.2^b) (fun p => pow_ne_zero _ (y_ne _)) ?_
  · rintro x y s t ⟨hy,eq,h⟩; subst t
    obtain ⟨U,hu,z⟩ := pivotA (a:=a) (b:=b) hy h
    exact ⟨U,hu,⟨x+s,by omega⟩,⟨y,by omega⟩,z⟩
  intro p q i k
  rw [remA,at_mono]
  conv_rhs => rw [show i.val = (i.val-a)+min a i.val by omega,pow_add]
  ring

theorem divideBPos (_ha : 1 ≤ a) (_hb : 1 ≤ b) : DivideB a b := by
  intro j hj hj' D hd diag
  refine projected_clear (E:=eta) (R:=remB) (projected_span hd ?_)
    (fun p => diag p.1 p.2 p.1)
    (fun p => by simp [atPair,eta,CharTwo.add_self_eq_zero])
    (fun p => x p.1^a) (fun p => pow_ne_zero _ (x_ne _)) ?_
  · rintro x y s t ⟨hy,eq,h⟩; subst s
    obtain ⟨U,hu,z⟩ := pivotB (a:=a) (b:=b) hy h
    exact ⟨U,hu,⟨x,by omega⟩,⟨y+t,by omega⟩,z⟩
  intro p q i k
  rw [remB,at_mono]
  conv_rhs => rw [show k.val = (k.val-b)+min b k.val by omega,pow_add]
  ring

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset Module MvPolynomial
noncomputable section
variable {a b j l m : ℕ}
set_option maxHeartbeats 1000000

theorem posFamiliesPos (G : B1 a b 1) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (A : BuildA G) (B : BuildB G) : Nonempty (PosFamilies G) := by
  choose U hu using Tagged.posA G A
  choose V hv using Tagged.posB G B
  exact ⟨⟨U,V,fun j h i => Classical.choice ((hu j h).1 i),fun j h i =>
    Classical.choice ((hv j h).1 i),fun j h => (hu j h).2,fun j h => (hv j h).2⟩⟩

end
end Harborth.OddGrid.Slot.Lim
