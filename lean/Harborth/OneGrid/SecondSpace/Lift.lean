import Harborth.OneGrid.OddSpace.Tagged
import Harborth.OneGrid.SecondSpace.LiftStep

/-!
# One grid: the second space: Lift
Paper: Section `sec:W2`, Proposition `prop:W2`.
Parts: LiftPath, LiftBuild, LiftDim, GridDivide, LiftComplete. Last result: `families`.
-/

/-! ### LiftPath -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim (edgeA edgeB eval_edgeA eval_edgeB convolution adjust path before ad_before)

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
end
end Harborth.OddPairs
end

/-! ### LiftBuild -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim (adjust repr_lim getTail extract_adjust coeffA coeffB H_A H_B lastA_zero lastB_zero)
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
end
end Harborth.OddPairs
end

/-! ### LiftDim -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim (vanish_inv Good incR_inj goodA goodB goodM labA_inj labB_inj
  dim_reduced x_ne y_ne)
theorem fullB (a b j : ℕ) (hj : 1 ≤ j) :
    Function.Injective (evalB (labA (a:=a) (b:=b)) (a+j) (b+j))ᵀ.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨p,r⟩
  exact congrFun (vanish_inv ((emb a b).injective.comp yin)
    (fun i => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne i))
    (show b < b+j by omega) (show b < a+b+1 by omega) (fun i => f (i,r)) (by
      intro m n
      have z := congrFun hf (r,m,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply] at z
      simpa [evalB,labA,Fintype.sum_prod_type,ite_mul] using z)) p

theorem fullA (a b j : ℕ) (hj : 1 ≤ j) :
    Function.Injective (evalA (labB (a:=a) (b:=b)) (a+j) (b+j))ᵀ.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨p,r⟩
  exact congrFun (vanish_inv ((emb a b).injective.comp xin)
    (fun i => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne i))
    (show a < a+j by omega) (show a < a+b+1 by omega) (fun i => f (i,r)) (by
      intro m n
      have z := congrFun hf (m,r,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply] at z
      simpa [evalA,labB,Fintype.sum_prod_type,ite_mul] using z)) p

theorem dimA (G : B1 a b 1) (j : ℕ) (hj : 1 ≤ j) :
    sigmaA G 0 j ≤ finrank (K a b) (limA G j) := by
  rw [limA,dim_reduced]
  exact Good.specialize (incR_inj a b) (goodA labA) (goodM labA G labA_inj)
    (fun i r => goodB labA r i) (fullB a b j hj)

theorem dimB (G : B1 a b 1) (j : ℕ) (hj : 1 ≤ j) :
    sigmaB G 0 j ≤ finrank (K a b) (limB G j) := by
  rw [limB,dim_reduced]
  exact Good.specialize (incR_inj a b) (goodB labB) (goodM labB G labB_inj)
    (fun i r => goodA labB r i) (fullA a b j hj)

end
end Harborth.OddPairs
end

/-! ### GridDivide -/
section
namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim (remA remB projected_clear projected_span x_ne y_ne)
theorem pivotA {X Y S : ℕ} (hy : Y+j ≤ b)
    (h : (S < a ∧ X+j ≤ a) ∨ (S = a ∧ X ≤ a)) :
    ∃ U ∈ span a b (fun x y s t => y+j≤b ∧ t=b ∧ s<a ∧ x+j<a),
      mono X Y S b = xi * U + mono (X+S-a) Y (min a (X+S)) b := by
  induction X generalizing S with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [mul_zero,zero_add,zero_add,Nat.sub_eq_zero_of_le (by omega),min_eq_right (by omega)]
  | succ X ih =>
    by_cases e : S = a
    · subst S
      exact ⟨0,Submodule.zero_mem _,by rw [mul_zero,zero_add,Nat.add_sub_cancel,min_eq_left (by omega)]⟩
    obtain ⟨U,hu,z⟩ := ih (S:=S+1) (by omega)
    refine ⟨mono X Y S b + U,Submodule.add_mem _ (mono_mem (by omega)) hu,?_⟩
    rw [show X+1+S=X+(S+1) by omega,mul_add,add_assoc,←z]
    have step : (xi : Poly a b) * mono X Y S b =
        mono (X+1) Y S b + mono X Y (S+1) b := by
      simp only [xi,mono,pow_succ];ring
    rw [step,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem divideA (_ha : 2 ≤ a) (_hb : 2 ≤ b) : DivideA a b := by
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

theorem pivotB {X Y S : ℕ} (hy : Y+j ≤ a)
    (h : (S < b ∧ X+j ≤ b) ∨ (S = b ∧ X ≤ b)) :
    ∃ U ∈ span a b (fun x y s t => x+j≤a ∧ s=a ∧ t<b ∧ y+j<b),
      mono Y X a S = eta * U + mono Y (X+S-b) a (min b (X+S)) := by
  induction X generalizing S with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [mul_zero,zero_add,zero_add,Nat.sub_eq_zero_of_le (by omega),min_eq_right (by omega)]
  | succ X ih =>
    by_cases e : S = b
    · subst S
      exact ⟨0,Submodule.zero_mem _,by rw [mul_zero,zero_add,Nat.add_sub_cancel,min_eq_left (by omega)]⟩
    obtain ⟨U,hu,z⟩ := ih (S:=S+1) (by omega)
    refine ⟨mono Y X a S + U,Submodule.add_mem _ (mono_mem (by omega)) hu,?_⟩
    rw [show X+1+S=X+(S+1) by omega,mul_add,add_assoc,←z]
    have step : (eta : Poly a b) * mono Y X a S =
        mono Y (X+1) a S + mono Y X a (S+1) := by
      simp only [eta,mono,pow_succ];ring
    rw [step,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem divideB (_ha : 2 ≤ a) (_hb : 2 ≤ b) : DivideB a b := by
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
end Harborth.OddPairs
end

/-! ### LiftComplete -/
section
namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.OddGrid.Slot.Lim.Tagged
variable (G : B1 a b 1)
theorem pickA (A : BuildA G) (j : ℕ) :
    ∃ T : Fin (sigmaA G 0 j) → Tail a b, ∀ _ : 1 ≤ j,
      (∀ i, Nonempty (PosA G j (T i))) ∧
      LinearIndependent (K a b) (fun i => (T i).e j) := by
  by_cases hj : 1 ≤ j
  · obtain ⟨u,li,hu⟩ := pick (limA G j) (dimA G j hj)
    have get (i : Fin (sigmaA G 0 j)) : ∃ T : Tail a b, Nonempty (PosA G j T) ∧
        xi * T.e j + topA (u i) ∈ span a b (inside a b) := by
      have hja : j ≤ a := by
        by_contra! h
        have z : u i = 0 := by
          funext k
          have := k.1.isLt
          omega
        exact li.ne_zero i z
      exact A j hj hja _ (hu i)
    choose T p e using get
    refine ⟨T,fun _ => ⟨p,?_⟩⟩
    apply recover _ (inj (a:=a) (b:=b) (S a) (Tm a b) (by unfold S Tm;intros;omega)) _ li xi
    · intro i
      simpa only [topA,mono_eq] using e i
    · intro i
      simp [inside,expo,S,Tm]
      omega
  exact ⟨fun _ => nilTail a b,fun h => (hj h).elim⟩

theorem pickB (A : BuildB G) (j : ℕ) :
    ∃ T : Fin (sigmaB G 0 j) → Tail a b, ∀ _ : 1 ≤ j,
      (∀ i, Nonempty (PosB G j (T i))) ∧
      LinearIndependent (K a b) (fun i => (T i).e j) := by
  by_cases hj : 1 ≤ j
  · obtain ⟨u,li,hu⟩ := pick (limB G j) (dimB G j hj)
    have get (i : Fin (sigmaB G 0 j)) : ∃ T : Tail a b, Nonempty (PosB G j T) ∧
        eta * T.e j + topB (u i) ∈ span a b (inside a b) := by
      have hja : j ≤ b := by
        by_contra! h
        have z : u i = 0 := by
          funext k
          have := k.2.1.isLt
          omega
        exact li.ne_zero i z
      exact A j hj hja _ (hu i)
    choose T p e using get
    refine ⟨T,fun _ => ⟨p,?_⟩⟩
    apply recover _ (inj (a:=a) (b:=b) (Tm b a) (S b) (by unfold S Tm;intros;omega)) _ li eta
    · intro i
      simpa only [topB,mono_eq] using e i
    · intro i
      simp [inside,expo,S,Tm]
      omega
  exact ⟨fun _ => nilTail a b,fun h => (hj h).elim⟩

theorem families (ha : 2 ≤ a) (hb : 2 ≤ b) (G : B1 a b 1) : Nonempty (Families G) := by
  choose U hu using pickA G (buildA G ha (divideA ha hb))
  choose V hv using pickB G (buildB G hb (divideB ha hb))
  exact ⟨⟨U,V,fun j h _ i => Classical.choice ((hu j h).1 i),fun j h _ i =>
    Classical.choice ((hv j h).1 i),fun j h _ => (hu j h).2,fun j h _ => (hv j h).2⟩⟩

end
end Harborth.OddPairs
end
