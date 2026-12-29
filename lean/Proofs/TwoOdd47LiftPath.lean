import TwoOdd47LiftStep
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

open Harborth.ThreeOdd47.Slot.Lim (edgeA edgeB eval_edgeA eval_edgeB convolution adjust path before ad_before)

lemma pathA (ha : 2 ≤ a) (hj : 1 ≤ j) (ja : j ≤ a) (div : DivideA a b)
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
    obtain ⟨d,hd,eq,ke⟩ := stepA ha hj ja div h (by intro p q;rw [← e,z])
    exact ⟨d,⟨hd,fun p q => (e p q).trans (eq p q)⟩,h,eq,ke⟩
  have init : ∃ d, I 0 d ∧ P 0 0 d :=
    go 0 0 (by simpa [Lim.before] using hH 0) (by intros;simp [Lim.before,Lim.convolution])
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
    rw [Lim.before,Lim.convolution,map_add,map_add,map_mul,map_mul,h.2]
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
#print axioms pathA
lemma pathB (hb : 2 ≤ b) (hj : 1 ≤ j) (jb : j ≤ b) (div : DivideB a b)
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
    obtain ⟨d,hd,eq,ke⟩ := stepB hb hj jb div h (by intro p q;rw [← e,z])
    exact ⟨d,⟨hd,fun p q => (e p q).trans (eq p q)⟩,h,eq,ke⟩
  have init : ∃ d, I 0 d ∧ P 0 0 d :=
    go 0 0 (by simpa [Lim.before] using hH 0) (by intros;simp [Lim.before,Lim.convolution])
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
    rw [Lim.before,Lim.convolution,map_add,map_add,map_mul,map_mul,h.2]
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
#print axioms pathB
