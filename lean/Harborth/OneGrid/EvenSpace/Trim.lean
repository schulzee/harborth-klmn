import Harborth.Count.Even.Samples
import Harborth.OneGrid.EvenSpace.Api
import Harborth.OneGrid.EvenLifts.ProductTests
import Harborth.EvenGrid.Exchange

/-!
# One grid: the first space for an even grid: Trim
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: Diag, Replace, Narrow, Cumul, Extended, Adjust, TestsA, Trim, Regular, Linear, Make, Final.
Last result: `exact_of_unique`.
-/

/-! ### Diag -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem conv_diag (hf : f ∈ specA D j) (hn : Normalized f P)
    (m : ℕ) (p : A a) (q t : A d) :
    conv (numerator P) m q p t p = correction P m q p t p := by
  have e (n : ℕ) : lead (atOrder P n) q p t p = edge P n q p t p := by
    apply CharTwo.add_eq_zero.mp
    rw [← edge_diag,last_zero hf hn,Polynomial.coeff_zero]
  induction m with
  | zero =>
    change coeffs (numerator P) 0 q p t p = _
    rw [num,correction,second_zero]
    simp only [xp,sr,Pi.add_apply,e,edge_zero,Pi.mul_apply,Pi.zero_apply,mul_zero,zero_add]
  | succ m ih =>
    have g : (V a d * conv (numerator P) m) q p t p =
        (V a d * (xp a d * second P m)) q p t p := by
      change V a d q p t p * conv (numerator P) m q p t p = _
      rw [ih];rfl
    rw [move] at g
    rw [conv_succ,num,correction,advance]
    change ((powT a d * lead (atOrder P (m+1))) + sr a d * Y a d j (atOrder P (m+1))) q p t p + (V a d * conv (numerator P) m) q p t p = _
    rw [g]
    simp only [Pi.add_apply,Pi.mul_apply,e,xp,sr]
    ring_nf
    simp [CharTwo.two_eq_zero]

open scoped Matrix
theorem interp_pow {k : Type} [Field k] {n : ℕ} {x : Fin n → k}
    (hx : Function.Injective x) (b : ℕ) :
    ∃ c : Fin n → k, ∀ i, ∑ r, c r * x i ^ r.val = x i ^ b := by
  let A := Matrix.vandermonde x
  let v := fun i => x i ^ b
  refine ⟨A⁻¹ *ᵥ v,fun i => ?_⟩
  have e : A *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)),Matrix.one_mulVec]
  simpa only [Matrix.mulVec,dotProduct,A,Matrix.vandermonde_apply,mul_comm,v] using congrFun e i

end
end Harborth.EvenGrid.Positive
end

/-! ### Replace -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem pow_add_of_sub_min {k : Type} [Field k] (x : k) (n a : ℕ) :
    x^(n-a) * x^(min n a) = x^n := by rw [← pow_add];congr 1;omega

def narrow (a d : ℕ) (e : Powers) :=
  e.s ≤ a ∧ e.y < a ∧ e.u < d ∧ e.v+2 ≤ d

theorem replace_corr (P : Coeff a d j) (m : ℕ) :
    ∃ L ∈ spanOf (narrow a d), ∀ p q t, L q p t p = correction P m q p t p := by
  unfold correction
  have h := second_mem P m
  generalize second P m = S at *
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold shiftBox at he
    obtain ⟨c,hc⟩ := interp_pow (s_injective (a:=a) (d:=d)) (e.s+1+e.y)
    refine ⟨∑ r : A a, c r • mono ⟨e.u,r.val-(a-1),e.v,min r.val (a-1)⟩,
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (mon_mem _ ?_),?_⟩
    · simp only [narrow];omega
    intro p q t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,xp,mono]
    calc
      _ = (∑ r : A a, c r * s p ^ r.val) * (u q ^ e.u * u t ^ e.v) := by
        rw [sum_mul]
        apply sum_congr rfl; intro r _
        rw [← pow_add_of_sub_min (s (d:=d) p) r.val (a-1)]
        ring
      _ = _ := by rw [hc];simp only [pow_add,pow_one];ring
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add f g _ _ h k =>
    obtain ⟨L,hL,l⟩ := h
    obtain ⟨R,hR,r⟩ := k
    exact ⟨L+R,Submodule.add_mem _ hL hR,by simp only [mul_add,Pi.add_apply,l,r,implies_true]⟩
  | smul c f _ h =>
    obtain ⟨L,hL,l⟩ := h
    exact ⟨c • L,Submodule.smul_mem _ c hL,by simp only [mul_smul_comm,Pi.smul_apply,l,implies_true]⟩
end
end Harborth.EvenGrid.Positive
end

/-! ### Narrow -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem narrow_mem (P : Coeff a d j) {m : ℕ} (hm : m ≤ j) :
    correction P m ∈ spanOf (narrow a d) := by
  unfold correction
  have h := second_mem P m
  generalize second P m = S at *
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold shiftBox at he
    have e' : xp a d * mono e = mono ⟨e.u,e.s+1,e.v,e.y⟩ := by
      funext q p t r; simp only [Pi.mul_apply,xp,mono,pow_succ]; ring
    rw [e'];apply mon_mem; simp only [narrow];omega
  | zero => simp
  | add f g _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
  | smul c f _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h

theorem narrow_step {L : Slot a d} (h : L ∈ spanOf (narrow a d)) :
    V a d * L ∈ spanOf (boxB a d 1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold narrow at he
    have e' : V a d * mono e = mono ⟨e.u,e.s,e.v+1,e.y+1⟩ := by
      funext q p t r; simp only [Pi.mul_apply,V,mono,pow_succ]; ring
    rw [e'];apply mon_mem; simp only [boxB];omega
  | zero => simp
  | add f g _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
  | smul c f _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h

theorem coeff_mem (P : Coeff a d j) (m : ℕ) :
    coeffs (numerator P) m ∈ spanOf (boxB a d 1) := by
  have e : coeffs (numerator P) m = ∑ i, (P i).coeff m • mono (sh i) := by
    funext q p t r
    simp only [coeffs,numerator,Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e];apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem;apply mon_mem
  have := i.2.1.isLt
  simp only [boxB,sh];omega

end
end Harborth.EvenGrid.Positive
end

/-! ### Cumul -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def raw (P : Coeff a d j) (i : ℕ) := kappa P (j-i)
theorem cumul_sum (P : Coeff a d j) (m : ℕ) :
    cumul P m = ∑ h ∈ range (m+1), V a d ^ h * kappa P (m-h) := by
  induction m with
  | zero => simp [cumul]
  | succ m ih =>
    rw [sum_range_succ',cumul,ih,mul_sum,add_comm]
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.add_sub_add_right,pow_succ',mul_assoc]

theorem tail_eq (P : Coeff a d j) {i : ℕ} (hi : i ≤ j) :
    tail j i (raw P) = cumul P (j-i) := by
  simp only [tail,cumul_sum,raw,Nat.sub_sub,show j+1-i=j-i+1 by omega]

theorem free_corr (hf : f ∈ specA D j) (hn : Normalized f P) (hj : j ≤ a)
    (m : ℕ) {C : Slot a d} (hC : C ∈ spanOf (narrow a d))
    {L : Slot a d} (hL : L ∈ spanOf (box a d j)) (hd : ∀ p q r, L q p q r = 0) :
    M D ((conv (numerator P) m + C) * L) = 0 := by
  rw [mul_comm, mul_add,map_add,EvenGrid.Positive.extract (rational_zero hn hf hj L hL hd),zero_add]
  apply product_free D hL hC
  simp only [narrow,box,short];intros;omega

theorem raw_general (hf : f ∈ specA D j) (hn : Normalized f P) (hj : j ≤ a)
    (i : ℕ) (hi : i ≤ j) (L : Slot a d) (hL : L ∈ spanOf (box a d j))
    (hd : ∀ p q r, L q p q r = 0) : M D (Special.xi a d * tail j i (raw P) * L) = 0 := by
  rw [tail_eq P hi, ← num_correct hf hn _ (Nat.sub_le _ _)]
  exact free_corr hf hn hj _ (narrow_mem P (Nat.sub_le _ _)) hL hd

end
end Harborth.EvenGrid.Positive
end

/-! ### Extended -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem extended (hf : f ∈ specA D j) (hn : Normalized f P) (hj : j ≤ a)
    {z : ℕ → Slot a d} (A : ReadyA D j z) (he : A.e = raw P) : extendA A := by
  have ex (n : ℕ) : ∃ C ∈ spanOf (narrow a d),
      (∀ p q t, C q p t p = correction P (j+n) q p t p) ∧ (n=0 → C = correction P j) := by
    by_cases h : n = 0
    · subst n; exact ⟨_,narrow_mem P le_rfl,by simp⟩
    obtain ⟨C,hC,eq⟩ := replace_corr P (j+n)
    exact ⟨C,hC,eq,by simp [h]⟩
  choose C hc h using ex
  let U := fun n => conv (numerator P) (j+n) + C n
  have diag (n p q t) : U n q p t p = 0 := by
    simp only [U,Pi.add_apply,conv_diag hf hn,(h n).1,CharTwo.add_self_eq_zero]
  refine ⟨U,?_,fun n L hL hd => free_corr hf hn hj _ (hc n) hL hd,?_,?_⟩
  · rw [he,tail_eq P (Nat.zero_le _),Nat.sub_zero,← num_correct hf hn j le_rfl]
    simp only [U,Nat.add_zero,(h 0).2 rfl]
  · intro n
    unfold U
    rw [← Nat.add_assoc,conv_succ,mul_add,← add_assoc,add_right_comm _ (C (n+1)),
        add_assoc (coeffs _ _) (V a d * conv _ _) (V a d * conv _ _),twice,add_zero]
    exact Submodule.add_mem _ (Submodule.add_mem _ (coeff_mem P _) (Grid.lift_span (P:=narrow a d) (Q:=boxB a d 1) (by simp only [narrow,boxB];intros;omega) (hc _))) (narrow_step (hc _))
  · intro n p q t
    simp only [Pi.add_apply,Pi.mul_apply,diag,mul_zero,add_zero]

end
end Harborth.EvenGrid.Positive
end

/-! ### Adjust -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def low (a d : ℕ) (e : Powers) := e.y+2 ≤ a ∧ e.v < d

theorem adjust (hj : 0 < j) (e : Powers) (hs : e.s < a+j) (hy : e.y+2 ≤ a) :
    ∃ L ∈ spanOf (box a d j), L ∈ spanOf (low a d) ∧
      ∀ p q r, L q p q r = (mono ⟨e.u,e.s,e.v+1,e.y⟩ : Slot a d) q p q r := by
  obtain ⟨c,hc⟩ := interp_pow (u_injective (a:=a) (d:=d)) (e.u+(e.v+1))
  refine ⟨∑ r : A d, c r • mono ⟨r.val-(d-1),e.s,min r.val (d-1),e.y⟩,
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (mon_mem _ ?_),
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (mon_mem _ ?_),?_⟩
  · simp only [box];omega
  · simp only [low];omega
  intro p q t
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mono]
  calc
    _ = (∑ r : A d, c r * u q ^ r.val) * (s p ^ e.s * s t ^ e.y) := by
      rw [sum_mul]
      apply sum_congr rfl; intro r _
      rw [← pow_add_of_sub_min (u (a:=a) q) r.val (d-1)]
      ring
    _ = _ := by rw [hc];simp only [pow_add];ring

theorem low_zero (hf : f ∈ specA D j) (hn : Normalized f P)
    {L : Slot a d} (h : L ∈ spanOf (low a d)) :
    M D (Special.xi a d * tail j j (raw P) * L) = 0 := by
  rw [tail_eq P le_rfl,Nat.sub_self,← num_correct hf hn 0 (by omega),add_mul,map_add]
  change M D (coeffs (numerator P) 0 * L) + _ = _
  rw [product_free D (coeff_mem P 0) h (by simp only [boxB,low,short]; intros;omega),
    product_free D (narrow_mem P (Nat.zero_le _)) h
      (by simp only [narrow,low,short];intros;omega),add_zero]

end
end Harborth.EvenGrid.Positive
end

/-! ### TestsA -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem raw_tests (hf : f ∈ specA D j) (hn : Normalized f P)
    (hj : j ≤ a) (h : 0 < j) (i : ℕ) (hi : i ≤ j) (e : Powers) (he : testA a d j i e) :
    M D (wz a d * tail j i (raw P) * mono e) = 0 := by
  let G : Slot a d := mono ⟨e.u+1,e.s,e.v,e.y⟩
  let H : Slot a d := mono ⟨e.u,e.s,e.v+1,e.y⟩
  have e1 : eta a d * mono e = G + H := by
    funext q p t r; simp only [Pi.add_apply,Pi.mul_apply,eta,G,H,mono,pow_succ];ring
  rw [show wz a d * tail j i (raw P) * mono e =
        Special.xi a d * tail j i (raw P) * (eta a d * mono e) by
        rw [show wz a d = Special.xi a d * eta a d from rfl];ring]
  obtain ⟨hy,hv,hs,hcase⟩ := he
  have hb : H ∈ spanOf (box a d j) := mon_mem _ (by simp only [box];omega)
  rcases hcase with hk|⟨hij,hk,hy'⟩
  · apply raw_general hf hn hj i hi
    · rw [e1];exact Submodule.add_mem _ (mon_mem _ (by simp only [box];omega)) hb
    intro p q r
    simp only [Pi.mul_apply,eta,CharTwo.add_self_eq_zero,zero_mul]
  subst i
  obtain ⟨L,hL,hF,eL⟩ := EvenGrid.Positive.adjust h e hs hy'
  have b := raw_general hf hn hj j le_rfl (H+L) (Submodule.add_mem _ hb hL) (by
    intro p q r; simp only [Pi.add_apply,H,eL,CharTwo.add_self_eq_zero])
  have hg : G ∈ spanOf (low a d) := mon_mem _ ⟨hy',hv⟩
  rw [mul_add,map_add, low_zero hf hn hF,add_zero] at b
  rw [e1,mul_add,map_add,low_zero hf hn hg,b,add_zero]

end
end Harborth.EvenGrid.Positive
end

/-! ### Trim -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def before (a d j i : ℕ) (e : Powers) :=
  ShapeA a d j i e ∨ (i = 0 ∧ EvenGrid.Positive.deltaA a d e)

theorem X_shaped (i : ℕ) (v : Small a d j) (hd : 0 < d) : X a d j v ∈ spanOf (ShapeA a d j i) := by
  have h := p_mem v
  change powT a d * Special.P a d j v ∈ _
  generalize Special.P a d j v = f at *
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold pbox at he
    have eq : powT a d * mono e = mono ⟨e.u,e.s,d-1,e.y⟩ := by
      funext i p q r
      simp only [powT,Pi.mul_apply,mono,he.2.2.2,pow_zero]; ring
    rw [eq]; apply mon_mem; simp only [ShapeA]; omega
  | zero => simp
  | add _ _ _ _ x y => rw [mul_add]; exact Submodule.add_mem _ x y
  | smul c _ _ t => rw [mul_smul_comm]; exact Submodule.smul_mem _ c t

theorem before_mem (P : Coeff a d j) (hj : 0 < j) (hd : 0 < d) (i : ℕ) (hi : i ≤ j) :
    raw P i ∈ spanOf (EvenGrid.Positive.before a d j i) := by
  unfold raw kappa first
  refine Submodule.add_mem _ (Grid.lift_span (fun _ => Or.inl) (X_shaped i _ hd))
    (Grid.lift_span ?_ (second_mem P (j-i)))
  simp only [shiftBox,EvenGrid.Positive.before,ShapeA,EvenGrid.Positive.deltaA];intros;omega

def trim (a d i : ℕ) : Slot a d →ₗ[K a d] Slot a d :=
  if i = 0 then Grid.select a d (fun e => e.s+2 ≤ a) else LinearMap.id

theorem trimmed_memA {J : Slot a d} {i : ℕ} (h : J ∈ spanOf (EvenGrid.Positive.before a d j i)) :
    trim a d i J ∈ spanOf (ShapeA a d j i) ∧ J + trim a d i J ∈ spanOf (EvenGrid.Positive.deltaA a d) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    have hs : Grid.support a d e := by
      simp only [Grid.support,EvenGrid.Positive.before,ShapeA,EvenGrid.Positive.deltaA] at *;omega
    rcases he with g|⟨rfl,g⟩
    · have eq : trim a d i (mono e) = mono e := by
        unfold trim;split
        · rw [Grid.select_mono hs,if_pos (by unfold ShapeA at g;omega)]
        rfl
      rw [eq,twice]
      exact ⟨mon_mem _ g,Submodule.zero_mem _⟩
    rw [trim,if_pos rfl,Grid.select_mono hs,if_neg (by unfold EvenGrid.Positive.deltaA at g;omega),add_zero]
    exact ⟨Submodule.zero_mem _,mon_mem _ g⟩
  | zero => simp
  | add _ _ _ _ x y =>
    rw [map_add,add_add_add_comm]
    exact ⟨Submodule.add_mem _ x.1 y.1,Submodule.add_mem _ x.2 y.2⟩
  | smul c _ _ t =>
    rw [map_smul,← smul_add]
    exact ⟨Submodule.smul_mem _ c t.1,Submodule.smul_mem _ c t.2⟩

end
end Harborth.EvenGrid.Positive
end

/-! ### Regular -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def regular (D : B1 a d) (j : ℕ) : Submodule (K a d) (Coeff a d j) where
  carrier := {P | ∃ f ∈ specA D j, Normalized f P}
  zero_mem' := ⟨0,Submodule.zero_mem _,by intro i; simp⟩
  add_mem' := by
    rintro P Q ⟨f,hf,hp⟩ ⟨g,hg,hq⟩
    refine ⟨f+g,Submodule.add_mem _ hf hg,fun i => ?_⟩
    simp only [Pi.add_apply,map_add,hp i,hq i,mul_add]
  smul_mem' := by
    rintro c P ⟨f,hf,hp⟩
    refine ⟨emb a d c • f,Submodule.smul_mem _ _ hf,fun i => ?_⟩
    simp only [Pi.smul_apply,Polynomial.smul_eq_C_mul,map_mul,inc_emb,hp i,smul_eq_mul]
    ring

def reduceReg (D : B1 a d) (j : ℕ) : ↥(regular D j) →ₗ[K a d] ↥(limA D j) where
  toFun x := ⟨atOrder x.val 0,by
    obtain ⟨f,hf,hp⟩ := x.property
    exact ⟨x.val,⟨f,hf,funext fun i => (hp i).symm⟩,fun i => rfl⟩⟩
  map_add' := by
    intros; apply Subtype.ext;funext i;simp [atOrder]
  map_smul' := by
    intros; apply Subtype.ext;funext i;simp [atOrder]

theorem section_exists (D : B1 a d) (j : ℕ) :
    ∃ S : ↥(limA D j) →ₗ[K a d] ↥(regular D j), ∀ x, atOrder (S x).val 0 = x.val := by
  have h : Function.Surjective (reduceReg D j) := by
    intro v
    obtain ⟨g,⟨f,hf,eq⟩,c⟩ := v.property
    exact ⟨⟨g,f,hf,fun i => (congrFun eq i).symm⟩,Subtype.ext (funext c)⟩
  obtain ⟨S,hS⟩ := (reduceReg D j).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨S,fun x => congrArg Subtype.val (DFunLike.congr_fun hS x)⟩

end
end Harborth.EvenGrid.Positive
end

/-! ### Linear -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def rawLin (a d j i : ℕ) : Coeff a d j →ₗ[K a d] Slot a d where
  toFun P := raw P i
  map_add' := by
    intro P Q
    have e : atOrder (P+Q) (j-i) = atOrder P (j-i) + atOrder Q (j-i) := by
      funext; simp [atOrder]
    unfold raw kappa first
    rw [e,map_add,add_add_add_comm (X a d j _) (second P _) (X a d j _) (second Q _)]
    congr 1
    simp only [second,part,Pi.add_apply,Polynomial.coeff_add,add_smul,← sum_add_distrib]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro l _
    split <;> simp
  map_smul' := by
    intro c P
    have e : atOrder (c • P) (j-i) = c • atOrder P (j-i) := by funext; simp [atOrder]
    unfold raw kappa first
    rw [e,map_smul,RingHom.id_apply,smul_add]
    congr 1
    simp only [second,part,Pi.smul_apply,Polynomial.coeff_smul,smul_eq_mul,mul_smul,smul_sum]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro l _
    split <;> simp

end
end Harborth.EvenGrid.Positive
end

/-! ### Make -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def from_regular (hj : 0 < j) (ha : j ≤ a) (hd : 0 < d)
    (P : ↥(regular D j)) : ReadyA D j (fun i => trim a d i (raw P.val i)) where
  e := raw P.val
  same := by intro i h; rw [trim,if_neg (by omega)];rfl
  correction := (trimmed_memA (before_mem P.val hj hd 0 (by omega))).2
  tests := by
    obtain ⟨f,hf,hn⟩ := P.property
    exact raw_tests hf hn ha hj
  general := by
    obtain ⟨f,hf,hn⟩ := P.property
    exact raw_general hf hn ha

theorem make (ha : 2 ≤ a) (hd : 2 ≤ d) (D : B1 a d) :
    ∃ A : ALifts D, ∀ j x, extendA (A.readyA j x) := by
  choose S hS using section_exists D
  have pos (j : Level a d) : 0 < j.val := (mem_Icc.mp j.property).1
  have le (j : Level a d) : j.val ≤ a := by have := (mem_Icc.mp j.property).2;omega
  refine ⟨{
    eA := fun j i => (trim a d i).comp ((rawLin a d j.val i).comp
      ((regular D j.val).subtype.comp (S j.val)))
    shapeA := fun j i hi x =>
      (trimmed_memA (before_mem (S j.val x).val (pos j) (by omega) i hi)).1
    topA := ?_
    readyA := fun j x => from_regular (pos j) (le j) (by omega) (S j.val x)
  },?_⟩
  · intro j x
    change trim a d j.val (raw (S j.val x).val j.val) = _
    rw [trim,if_neg (pos j).ne',LinearMap.id_apply,raw,Nat.sub_self,kappa,first,second_zero,hS]
  · intro j x
    obtain ⟨f,hf,hn⟩ := (S j.val x).property
    exact extended hf hn (le j) _ rfl

end
end Harborth.EvenGrid.Positive
end

/-! ### Final -/
section
namespace Harborth.EvenGrid.Positive
open Common Common.Ordered Grid
open Harborth.Formula Harborth.Straight
noncomputable section
set_option maxHeartbeats 1500000

def Uniqueness : Prop :=
  ∀ {a d} {D : B1 a d} (F : Full D), 2 ≤ a → 2 ≤ d →
    (∀ J ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift,
      ∀ L ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift, form D J L = 0) →
    ∀ J ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift, Vanish D J →
      (∀ i p, J i p i p = 0) → J = 0

theorem exact_of_unique (h : Uniqueness) : ExactGrid := by
  apply of_lifts
  intro a d ha hd D
  obtain ⟨A,hA⟩ := make ha hd D
  obtain ⟨B⟩ := exchange (fun ha hd D => ⟨(make ha hd D).choose⟩) ha hd D
  let F := combine A B
  have prod := tests F ha hd hA
  exact ⟨⟨Special.projections D (by omega) (by omega) 0, F.toLiftFamily.lift,
    F.toLiftFamily.recover (by omega), F.toLiftFamily.caps, prod, h F ha hd prod⟩⟩

end
end Harborth.EvenGrid.Positive
end
