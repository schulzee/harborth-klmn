import ThreeOdd47LiftDualB
import ThreeOdd47Mask
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial
abbrev GridPoly (a b : ℕ) := Grid a b → Grid a b → Polynomial (K a b)

def peel (R : GridPoly a b) : GridPoly a b := fun p q =>
  divX (R p q) + C (x q.1 * y q.2 * (R p q).coeff 0)

variable {G : B1 a b 1} {D : Poly a b} {R : GridPoly a b}

def init (G : B1 a b 1) (R : GridPoly a b) (D : Poly a b) :=
  ∑ p, ∑ q, wt p * wt q * spoke G p q * atPair p q D * (R p q).coeff 0

theorem init_zero (h : rational G R D = 0) : init G R D = 0 := by
  refine Red.eq_zero ?_ h
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  simpa only [coeff_zero_eq_eval_zero,mul_one,tau] using
    (((Red.const (wt p * wt q * spoke G p q * atPair p q D)).mul (Red.poly (R p q))).mul
      (cutoff_red (x q.1) (y q.2)))

lemma peel_frac (u v : K a b) (P : Polynomial (K a b)) :
    tau a b * inc (divX P + C (u*v*P.coeff 0)) *
      (1 + tau a b * emb a b u * emb a b v)⁻¹ =
    inc P * (1 + tau a b * emb a b u * emb a b v)⁻¹ + emb a b (P.coeff 0) := by
  have nz : 1 + tau a b * emb a b u * emb a b v ≠ 0 := by
    apply (Red.one.add ((eps_red.mul (Red.const u)).mul (Red.const v))).ne_zero
    simp
  have e : tau a b * inc (divX P) + emb a b (P.coeff 0) = inc P := by
    simpa only [map_add,map_mul,tau,eps,inc_emb] using congrArg inc (X_mul_divX_add P)
  rw [map_add,inc_emb,map_mul,map_mul,← e]
  field_simp
  ring_nf
  simp [show (2 : Ext a b) = 0 by exact CharP.cast_eq_zero _ 2]

theorem peel_zero (h : rational G R D = 0) : rational G (peel R) D = 0 := by
  apply mul_left_cancel₀ (tau_ne (K a b))
  change tau a b * _ = _
  rw [mul_zero,← add_zero (0 : Ext a b)]
  nth_rw 1 [← h]
  rw [← map_zero (emb a b),← init_zero h]
  simp only [rational,init,map_sum,map_mul,peel,mul_sum,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  have z := peel_frac (x q.1) (y q.2) (R p q)
  simp only [map_mul] at z
  linear_combination emb a b (wt p) * emb a b (wt q) * emb a b (spoke G p q) *
    emb a b (atPair p q D) * z

def convolution (H : ℕ → Poly a b) : ℕ → Poly a b
  | 0 => H 0
  | m+1 => H (m+1) + v * convolution H m

lemma peel_coeff (R : GridPoly a b) (p q : Grid a b) (m n : ℕ) :
    (peel^[m] R p q).coeff (n+1) = (R p q).coeff (n+1+m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',peel,coeff_add,coeff_C,if_neg (by omega),add_zero,
      coeff_divX,ih,show n+1+1+m=n+1+(m+1) by omega]

lemma peel_value (H : ℕ → Poly a b)
    (hH : ∀ m p q, (R p q).coeff m = atPair p q (H m))
    (p q : Grid a b) (m : ℕ) :
    (peel^[m] R p q).coeff 0 = atPair p q (convolution H m) := by
  induction m with
  | zero => exact hH _ _ _
  | succ m ih =>
    rw [Function.iterate_succ_apply',peel,coeff_add,coeff_C_zero,coeff_divX,peel_coeff,
      show 0+1+m=m+1 by omega,hH,ih,convolution,map_add]
    simp [atPair,v]

theorem extract (H : ℕ → Poly a b)
    (hH : ∀ m p q, (R p q).coeff m = atPair p q (H m)) (h : rational G R D = 0)
    (m : ℕ) : M G (convolution H m * D) = 0 := by
  have h0 : rational G (peel^[m] R) D = 0 := by
    induction m with
    | zero => exact h
    | succ m ih => rw [Function.iterate_succ_apply'];exact peel_zero ih
  rw [M,fold_apply,← init_zero h0]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  rw [peel_value H hH]
  simp [atPair];ring
#print axioms extract

def adjust (H C : ℕ → Poly a b) : ℕ → Poly a b
  | 0 => H 0 + C 0
  | m+1 => H (m+1) + C (m+1) + v * C m

lemma conv_adjust (H C : ℕ → Poly a b) (m : ℕ) :
    convolution (adjust H C) m = convolution H m + C m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [convolution,adjust,ih,convolution,mul_add]
    rw [show ∀ x y z w : Poly a b, x+y+z+(w+z) = x+w+y from fun x y z w => by
      rw [show x+y+z+(w+z) = x+w+y+(z+z) by ring,CharTwo.add_self_eq_zero,add_zero]]

theorem extract_adjust (H C : ℕ → Poly a b)
    (hH : ∀ m p q, (R p q).coeff m = atPair p q (H m))
    (hC : ∀ m, C m ∈ span a b (fun _ _ s t => s < a ∧ t < b))
    (hD : D ∈ span a b (fun _ _ s t => s ≤ a ∧ t ≤ b))
    (h : rational G R D = 0) (m : ℕ) :
    M G (convolution (adjust H C) m * D) = 0 := by
  rw [conv_adjust,add_mul,map_add,extract H hH h,zero_add]
  exact free_target G (span_mul (hC m) hD (by intros;omega))
#print axioms extract_adjust
