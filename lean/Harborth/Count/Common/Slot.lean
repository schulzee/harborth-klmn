import Mathlib
import Harborth.Tools.Formula
import Harborth.Tools.Detectors
import Harborth.Tools.Balanced
import Harborth.Tools.Moments
import Harborth.Tables.Cycles
import Harborth.UpperBound.Placement
import Harborth.UpperBound.GeneralPosition
import Harborth.UpperBound.Segments
import Harborth.UpperBound.AffineArcs
import Harborth.Tables.Field
import Harborth.Count.Common.Path
import Harborth.Tools.Split
import Harborth.Count.Common.Leading
import Harborth.Tables.Count

/-!
# The count: common tools for one grid: Slot
Paper: Section `sec:count`.
Parts: Double, Variance, Both, Slot, SlotSpan, Atoms, DiagonalPath, ColumnPath, ColumnDeriv, ....
Main result: `BipTable.estimate`, the bound for a bipartite table with an even part (`cor:bipeven`).
-/

/-! ### Double -/
section
namespace Harborth.Common.BipTable
open Finset Module Harborth.Lists.Positive.Filtration
noncomputable section
variable {C K : Type} [Fintype C] [DecidableEq C] {a : ℕ}
variable (B : BipTable a C)

def oneWay (i j : C) : ℤ :=
  ↑(univ.filter fun z : A a × A a => z.1 < z.2 ∧ B.R (z.1,i) (z.2,j) = 1).card

def count : ℤ := ∑ i, ∑ j, if i = j then 0 else B.oneWay i j

theorem two_way {i j : C} (h : i ≠ j) :
    (B.cells.hits i j).card = B.oneWay i j + B.oneWay j i := by
  unfold Cells.hits oneWay
  rw [card_filter]
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,cells]
  conv_rhs => rhs; rw [← (Equiv.prodComm (A a) (A a)).sum_comp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨p,q⟩ _
  simp only [Equiv.prodComm_apply,Prod.swap_prod_mk]
  by_cases e : p = q
  · simp [e]
  have g := B.separate i j p q h e
  rcases lt_or_gt_of_ne e with u|u <;> by_cases f : B.R (q,j) (p,i) = 1 <;> simp [e,u,not_lt.mpr u.le,g,f]

variable [Field K] [CharP K 2] [Algebra F K] (x : A a → K)
theorem total (ha : 2 ≤ a) (hx : AlgebraicIndependent F x) (b : C) :
    (Fintype.card C : ℤ)*(Fintype.card C-1)*(Fintype.card (BoxIndex a) : ℤ) ≤
      2*B.count + ∑ i, ∑ j, (finrank K ↥(B.cells.U x b j ⊓ B.cells.V x b i) : ℤ) := by
  let c (i j : C) : ℤ := if i = j then 0 else B.oneWay i j
  let r : ℤ := Fintype.card (BoxIndex a)
  have diag : (∑ i : C, ∑ j : C, if i = j then 0 else r) =
      (Fintype.card C : ℤ)*(Fintype.card C-1)*r := by
    simp_rw [show ∀ i j : C, (if i = j then 0 else r) = r - (if i = j then r else 0)
      from fun i j => by split <;> simp,sum_sub_distrib]
    simp
    ring
  rw [← diag,two_mul,show B.count = ∑ i, ∑ j, c i j from rfl]
  conv_rhs => lhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : i = j
  · simp [c,e]
  simp only [c,e,Ne.symm e,if_false]
  rw [← B.two_way e,add_comm]
  unfold r
  exact_mod_cast B.cells.cost x ha hx b i j

end
end Harborth.Common.BipTable
end

/-! ### Variance -/
section
namespace Harborth.Common.BipTable
open Finset Module Harborth.Lists.Positive.Filtration Harborth.Formula
noncomputable section

def eightVariance (n : ℕ) (m : ℕ → ℤ) : ℤ :=
  ∑ e ∈ range (n+1), (((2:ℤ)*e-n)^2 - Parity.eps n) * m e

theorem nonnegative (n : ℕ) (m : ℕ → ℤ) (hm : ∀ e, 0 ≤ m e) :
    0 ≤ eightVariance n m := by
  refine sum_nonneg fun e _ => mul_nonneg ?_ (hm e)
  unfold Parity.eps
  by_cases h : (2:ℤ)*e-n = 0
  · rw [h]; simp; omega
  have u : (2:ℤ)*e-n ≤ -1 ∨ 1 ≤ (2:ℤ)*e-n := by omega
  have l : ((2:ℤ)*e-n)^2 ≥ 1 := by rcases u with u|u <;> nlinarith
  omega

theorem variance_bound {n : ℕ} {r c : ℤ} {m : ℕ → ℤ}
    (mass : ∑ e ∈ range (n+1), m e = 2*r)
    (bound : (n:ℤ)*(n-1)*r ≤ 2*c + ∑ e ∈ range (n+1), (e:ℤ)*(n-e)*m e) :
    eightVariance n m ≤ 8*(c-r*z n) := by
  have eq : eightVariance n m =
      ((n:ℤ)^2 - Parity.eps n)*(2*r) - 4*∑ e ∈ range (n+1), (e:ℤ)*(n-e)*m e := by
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [eq]
  linear_combination 4*bound + 2*r*Parity.z_fourfold n

variable {C K : Type} [Fintype C] [DecidableEq C] {a : ℕ}
variable [Field K] [CharP K 2] [Algebra F K] [Infinite K]
variable (B : BipTable a C) (x : A a → K) (y : C → K)

theorem estimate (ha : 2 ≤ a) (hx : AlgebraicIndependent F x) (hy : Function.Injective y)
    (b : C) :
    let v := eightVariance (Fintype.card C) (w (D y (B.cells.U x b)))
    0 ≤ v ∧ v ≤ 8*(B.count - (z (2*a) : ℤ)*z (Fintype.card C)) := by
  have r : Fintype.card (BoxIndex a) = z (2*a) := by
    simp only [BoxIndex,Fintype.card_prod,Fintype.card_fin,z]
    congr 1 <;> omega
  have top := gain_top y (B.cells.U x b)
  rw [Fintype.card_sum,r,Nat.cast_add,← two_mul] at top
  refine ⟨nonnegative _ _ (weight_nonneg y _),variance_bound ((sum_w _ _).trans top) ?_⟩
  have h := B.total x ha hx b
  rw [r] at h
  exact h.trans (by gcongr; exact intersection y _ hy (B.cells.V x b) (B.cells.disjoint x ha hx b))

end
end Harborth.Common.BipTable
end

/-! ### Both -/
section
namespace Harborth.Common.Ordered
open Finset
noncomputable section
variable {a d : ℕ} (D : B1 a d)

def onBoth (J : Pair a d → K a d) :=
  ∑ z : Pair a d, scale z * algebraMap F (K a d) (D.R (.inl z.1) (.inl z.2)) * J z

theorem both (J : Pair a d → K a d) : onBoth D J =
    ∑ z ∈ crossings D, scale z * (J z + J z.swap) := by
  let f (z : Pair a d) := if z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2 ∧
    D.R (.inl z.1) (.inl z.2) = 1 then scale z * J z.swap else 0
  simp only [crossings,mul_add,sum_add_distrib,sum_filter]
  change _ = _ + ∑ z, f z
  rw [← Equiv.sum_comp (Equiv.prodComm (A a × A d) (A a × A d)) f,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨⟨p,i⟩,⟨r,q⟩⟩ _
  simp only [Equiv.prodComm_apply,Prod.swap_prod_mk,f]
  by_cases e : p = r
  · simp [e,scale,CharTwo.add_self_eq_zero]
  by_cases g : i = q
  · simp [g,scale,CharTwo.add_self_eq_zero]
  have sym := D.separate (.inl (p,i)) (.inl (r,q)) (by simp [Common.ends,Ne.symm e,Ne.symm g])
  have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases bits (D.R (.inl (r,q)) (.inl (p,i))) with h|h
  · simp [sym,h]
  rcases lt_or_gt_of_ne e with u|u <;> simp [sym,h,g,Ne.symm g,u,not_lt.mpr u.le,scale] <;> ring_nf <;> simp

end
end Harborth.Common.Ordered
end

/-! ### Slot -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Common.Cube Limits Path
noncomputable section
variable {a d c : ℕ} {D : B1 a d}

abbrev Slot (a d : ℕ) := A d → A a → A d → A a → K a d
def rev (J : Slot a d) : Slot a d := fun i p q r => J q r i p
def wz (a d : ℕ) : Slot a d := fun i p q r => (s p+s r)*(u i+u q)
def mono (e : Powers) : Slot a d :=
  fun i p q r => u i ^ e.u * s p ^ e.s * u q ^ e.v * s r ^ e.y

def R (D : B1 a d) : Slot a d →ₗ[K a d] K a d where
  toFun := slotSum D
  map_add' := by intros; simp [slotSum,mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [slotSum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def H (D : B1 a d) : Slot a d →ₗ[K a d] K a d where
  toFun := viaSum D
  map_add' := by intros; simp [viaSum,mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [viaSum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def flipMap (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun := rev
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem mono_sum (M : Kernel (K a d) a d) (e : Powers) :
    (∑ p, ∑ i, ∑ r, ∑ q, weight (s (d:=d)) p * weight (u (a:=a)) i *
      weight (s (d:=d)) r * weight (u (a:=a)) q * M p i r q * mono (a:=a) (d:=d) e i p q r) =
    pair M (mon s u e.s e.u) (mon s u e.y e.v) := by
  simp only [pair,applyGrid,mon,mono,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rev_mono (e : Powers) : rev (mono (a:=a) (d:=d) e) = mono e.flip := by
  funext i p q r
  simp only [mono,rev,Powers.flip]; ring

theorem mon_split (D : B1 a d) (e : Powers)
    (h : short a d e.s e.u ∨ short a d e.y e.v) :
    R D (mono e) = Common.Ordered.H D (mono e) + Common.Ordered.H D (rev (mono e)) := by
  rw [rev_mono]
  change slotSum D _ = viaSum D _ + viaSum D _
  unfold slotSum viaSum
  rw [mono_sum,mono_sum,mono_sum]
  exact Path.split D _ _ (h.imp (fun t => mon_cycle s_injective u_injective t.1 t.2)
    (fun t => mon_cycle s_injective u_injective t.1 t.2))

theorem via_cyclic (D : B1 a d) (e : Powers) (h : short a d e.s e.u) :
    Common.Ordered.H D (mono e) = 0 := by
  change viaSum D _ = 0
  unfold viaSum
  rw [mono_sum]
  exact via_zero D (mon_cycle s_injective u_injective h.1 h.2) _

end
end Harborth.Common.Ordered
end

/-! ### SlotSpan -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Common.Path
noncomputable section
variable {a d : ℕ}

def spanOf (P : Powers → Prop) : Submodule (K a d) (Slot a d) :=
  Submodule.span (K a d) {v | ∃ e, P e ∧ v = mono e}

theorem mon_mem {P : Powers → Prop} (e : Powers) (he : P e) :
    mono e ∈ spanOf (a:=a) (d:=d) P := Submodule.subset_span ⟨e,he,rfl⟩

theorem bilinear {P Q : Powers → Prop} (B : Slot a d →ₗ[K a d] K a d)
    (base : ∀ e, P e → ∀ f, Q f → B (wz a d * mono e * mono f) = 0)
    {v w : Slot a d} (hv : v ∈ spanOf P) (hw : w ∈ spanOf Q) :
    B (wz a d * v * w) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨e,he,rfl⟩ := h
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨f,hf,rfl⟩ := h
      exact base e he f hf
    | zero => simp
    | add x y _ _ h g => rw [mul_add,map_add,h,g,add_zero]
    | smul c x _ h => rw [mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h g => rw [mul_add,add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]

def shiftP (e f : Powers) (i j : ℕ) : Powers :=
  ⟨e.u+f.u+i,e.s+f.s+j,e.v+f.v+(1-i),e.y+f.y+(1-j)⟩

theorem four_terms (e f : Powers) :
    wz a d * mono e * mono f =
      mono (shiftP e f 0 0) + mono (shiftP e f 0 1) +
      mono (shiftP e f 1 0) + mono (shiftP e f 1 1) := by
  funext i p q r
  simp only [wz,Pi.mul_apply,Pi.add_apply,mono,shiftP,pow_add,Nat.sub_zero,
    Nat.sub_self,pow_zero,pow_one]
  ring

def low (a d : ℕ) (e : Powers) := e.s+2 ≤ a ∧ e.u+2 ≤ d

end
end Harborth.Common.Ordered
end

/-! ### Atoms -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Common.Path Limits
noncomputable section
variable {a d : ℕ} {D : B1 a d} {ha : 0 < a}

theorem rev_span {P : Powers → Prop} {J : Slot a d}
    (h : J ∈ spanOf (fun e => P e.flip)) : rev J ∈ spanOf P := by
  change flipMap a d J ∈ spanOf P
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨e,he,rfl⟩ := h
    change rev (mono (a:=a) (d:=d) e) ∈ spanOf P
    rw [rev_mono]
    exact mon_mem _ he
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end
end Harborth.Common.Ordered
end

/-! ### DiagonalPath -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Common.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d} {ha : 0 < a}

def wu (a d : ℕ) : Slot a d := fun i p _ r => (s p+s r)*u i

end
end Harborth.Common.Ordered
end

/-! ### ColumnPath -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Common.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J : Slot a d}

def Vanish (D : B1 a d) (J : Slot a d) : Prop :=
  ∀ i p q r, p ≠ r → i ≠ q → D.R (.inl (p,i)) (.inl (r,q)) = 1 → J i p q r = 0

theorem column_swap (D : B1 a d) (i : A d) (f : A a → A a → K a d) :
    (∑ b, ∑ t ∈ univ.erase b, weight (s (d:=d)) b * weight s t * entry D b i t i *
      (f b t + f t b)) = ∑ b, ∑ t ∈ univ.erase b, weight (s (d:=d)) b * weight s t * f b t := by
  simp only [mul_add,sum_add_distrib]
  rw [Compare.off_swap (fun b t => weight (s (d:=d)) b * weight (s (d:=d)) t * Path.entry D b i t i * f t b),
    ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ne := (mem_erase.mp ht).1.symm
  have h : Path.entry D b i t i (k:=K a d) + Path.entry D t i b i = 1 := by
    rw [Path.entry,Path.entry,← map_add,Path.transpose_entry]
    simp [ne]
  rw [← add_mul,mul_comm (weight (s (d:=d)) t) (weight (s (d:=d)) b), ← mul_add,h,mul_one]

end
end Harborth.Common.Ordered
end

/-! ### ColumnDeriv -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Brackets Harborth.Tournaments
noncomputable section
theorem velocity_mul {k : Type} [Field k] (δ : Velocity k) (x y : k) :
    δ (x*y) = x*δ y + y*δ x := δ.leibniz x y
variable {a d : ℕ} {D : B1 a d} {J : Slot a d} {ha : 0 < a}

end
end Harborth.Common.Ordered
end

/-! ### ColumnMoment -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Common.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J : Slot a d} {ha : 0 < a}

def moment (i : A d) (e l : ℕ) : Slot a d →ₗ[K a d] K a d where
  toFun f := ∑ p, ∑ r, weight s p * weight s r * s p ^ e * s r ^ l * f i p i r
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem moment_eval (i : A d) (e l : ℕ) :
    moment i e l J = ∑ p, ∑ r, weight s p * weight s r * s p ^ e * s r ^ l * J i p i r := by
  rfl

end
end Harborth.Common.Ordered
end

/-! ### KeysBasis -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Common.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def recover {k : Type} [Field k] {n : ℕ} (x : Fin n → k) (m : ℕ) (i : Fin n) :=
  if h : m < n then (Matrix.vandermonde x)⁻¹ ⟨m,h⟩ i else 0

theorem recover_power {k : Type} [Field k] {n : ℕ} {x : Fin n → k}
    (hx : Function.Injective x) (m : ℕ) {e : ℕ} (he : e < n) :
    ∑ i, recover x m i * x i ^ e = if m = e then 1 else 0 := by
  by_cases hm : m < n
  · have h := Matrix.nonsing_inv_mul (Matrix.vandermonde x)
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
    have t := congrArg (fun M : Matrix (Fin n) (Fin n) k => M ⟨m,hm⟩ ⟨e,he⟩) h
    simpa [recover,hm,Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply] using t
  · simp [recover,hm,show m ≠ e by omega]

def decode (a d : ℕ) (e : Powers) : Slot a d →ₗ[K a d] K a d where
  toFun J := ∑ i, ∑ p, ∑ q, ∑ r,
    recover (u (a:=a)) e.u i * recover (s (d:=d)) e.s p *
    recover (u (a:=a)) e.v q * recover (s (d:=d)) e.y r * J i p q r
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end Harborth.Common.Ordered
end

/-! ### KeysDiff -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Brackets Harborth.Tournaments
noncomputable section
variable {a d p q e l : ℕ}
set_option maxHeartbeats 1000000

def paired {k : Type} [Field k] (x : A a → k) (i j : A a) (p q : ℕ) :=
  weight x i * weight x j * x i ^ p * x j ^ q

theorem col_velocity (a d n : ℕ) :
    ∃ δ : Velocity (K a d), (∀ i, δ (u i) = weight u i * u i ^ n) ∧
      (∀ r, δ (s r) = 0) ∧ (∀ r, δ (weight s r) = 0) := by
  let emb : A d ↪ T a d ⊕ T a d := ⟨fun i => .inl (.inr i), by intro i j h; simpa using h⟩
  obtain ⟨δ,hδ,hx⟩ := list_velocity emb n
  have hs (r : A a) : δ (s r) = 0 :=
    hx (.inl (.inl r)) (by rintro ⟨i,h⟩; exact Sum.inr_ne_inl (Sum.inl.inj h))
  refine ⟨δ,hδ,hs,fun r => ?_⟩
  rw [weight_eq,lagWt_eq_lagrangeWeight]
  exact d_const s_injective δ hs r

theorem diff_const {k : Type} [Field k] [CharP k 2] (δ η : Velocity k) (a b x : k)
    (hd : δ a = 0) (he : η a = 0) :
    η (δ (a*b*x^2)) = a*η (δ b)*x^2 := by
  simp only [velocity_mul,d_sq,hd,he,mul_zero,zero_add,add_zero]
  ring

def diffTerm (r t : A a) (i j : A d) (x : K a d) :=
  weight s r * weight s t * s r * (weight u i * weight u j * u i) * x^2

theorem differentiate (hp : p ≤ d) (hq : q < d) (he : e ≤ a) (hl : l < a) :
    ∃ δ : K a d →+ K a d, ∀ r t i j x,
      δ (diffTerm r t i j x) = (paired s r t e l * paired u i j p q * x)^2 := by
  obtain ⟨X,hX,xs,xw⟩ := col_velocity a d (2*p)
  obtain ⟨Y,hY,ys,yw⟩ := col_velocity a d (2*q+1)
  let emb : A a ↪ T a d ⊕ T a d := ⟨fun r => .inl (.inl r),by intro r t h; simpa using h⟩
  obtain ⟨A,hA,_⟩ := list_velocity emb (2*e)
  obtain ⟨B,hB,_⟩ := list_velocity emb (2*l+1)
  refine ⟨⟨⟨fun z => B (A (Y (X z))),by simp⟩,by intros; simp⟩,?_⟩
  intro r t i j x
  change B (A (Y (X (diffTerm r t i j x)))) = _
  unfold diffTerm paired
  rw [diff_const X Y _ _ _ (by simp [xs,xw]) (by simp [ys,yw]),
    pair_deriv u_injective hp hq X Y hX hY, mul_assoc, ← mul_pow]
  rw [velocity_mul A,d_sq,mul_zero,zero_add,velocity_mul B,d_sq,mul_zero,add_zero,
    pair_deriv s_injective he hl A B hA hB]
  ring

theorem binary_square (z : F) : (algebraMap F (K a d) z)^2 = algebraMap F (K a d) z := by
  rw [← map_pow,show z^2=z by revert z; decide]

theorem square_inj {x y : K a d} (h : x^2 = y^2) : x = y := by
  apply CharTwo.add_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [CharTwo.add_sq,h,CharTwo.add_self_eq_zero]

def Acts (δ : K a d →+ K a d) (p q e l : ℕ) :=
  ∀ r t i j x, δ (diffTerm r t i j x) = (paired s r t e l * paired u i j p q * x)^2

end
end Harborth.Common.Ordered
end
