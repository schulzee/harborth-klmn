import Harborth.Count.Common.Slot
import Harborth.OneGrid.EvenSpace.Point

/-!
# One grid: the first space for an even grid: Free
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: Peel, Extract, Basis, Central, Select, Center, Form, Products, Swap, BHigh, FreeTarget, Half,
Free, Column, Diagonal, Eval, Dual, Middle. Last result: `LevelZero.bound`.
-/

/-! ### Peel -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Polynomial
def peel (R : Tab a d) : Tab a d := fun q p t r =>
  divX (R q p t r) + C (s r * u t * (R q p t r).coeff 0)

variable {D : B1 a d} {L : Slot a d} {R : Tab a d}

def M (D : B1 a d) : Slot a d →ₗ[K a d] K a d where
  toFun J := ∑ p, ∑ q, ∑ r, ∑ t, w D p q r t * J q p t r
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def coeffs (R : Tab a d) (m : ℕ) : Slot a d := fun q p t r => (R q p t r).coeff m

theorem init_zero (h : rational D R L = 0) : M D (L * coeffs R 0) = 0 := by
  refine Red.eq_zero ?_ h
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  apply Red.sum; intro r _
  apply Red.sum; intro t _
  have v := Red.one.add ((eps_red.mul (Red.const (s (d:=d) r))).mul (Red.const (u t)))
  simpa [coeffs,coeff_zero_eq_eval_zero,mul_assoc] using
    (((Red.const (w D p q r t * L q p t r)).mul (Red.poly (R q p t r))).mul
      (v.inv (by simp)))

lemma peel_frac (u v : K a d) (P : Polynomial (K a d)) :
    eps (K a d) * inc (divX P + C (u*v*P.coeff 0)) *
      (1 + eps (K a d) * emb a d u * emb a d v)⁻¹ =
    inc P * (1 + eps (K a d) * emb a d u * emb a d v)⁻¹ + emb a d (P.coeff 0) := by
  have nz : 1 + eps (K a d) * emb a d u * emb a d v ≠ 0 := by
    apply (Red.one.add ((eps_red.mul (Red.const u)).mul (Red.const v))).ne_zero
    simp
  have e : eps (K a d) * inc (divX P) + emb a d (P.coeff 0) = inc P := by
    simpa only [map_add,map_mul,eps,inc_emb] using congrArg inc (X_mul_divX_add P)
  rw [map_add,inc_emb,map_mul,map_mul,← e]
  field_simp
  ring_nf
  simp [show (2 : Ext a d) = 0 by exact CharP.cast_eq_zero _ 2]

theorem peel_zero (h : rational D R L = 0) : rational D (EvenGrid.Positive.peel R) L = 0 := by
  apply mul_left_cancel₀ (tau_ne (K a d))
  rw [mul_zero,← add_zero (0 : Ext a d)]
  nth_rw 1 [← h]
  rw [← map_zero (emb a d),← EvenGrid.Positive.init_zero h]
  simp only [rational,M,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,coeffs,map_sum,map_mul,EvenGrid.Positive.peel,
    mul_sum,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro t _
  have z := EvenGrid.Positive.peel_frac (s r) (u t) (R q p t r)
  simp only [map_mul] at z
  linear_combination emb a d (w D p q r t) * emb a d (L q p t r) * z

end
end Harborth.EvenGrid.Positive
end

/-! ### Extract -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Polynomial

def V (a d : ℕ) : Slot a d := fun _ _ t r => s r * u t
def conv (R : Tab a d) (m : ℕ) := coeffs (EvenGrid.Positive.peel^[m] R) 0

theorem peel_coeff (R : Tab a d) (q p t r) (m n : ℕ) :
    (EvenGrid.Positive.peel^[m] R q p t r).coeff (n+1) = (R q p t r).coeff (n+1+m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',EvenGrid.Positive.peel,coeff_add,coeff_C,if_neg (by omega),add_zero,
      coeff_divX,ih,show n+1+1+m=n+1+(m+1) by omega]

theorem conv_succ (R : Tab a d) (m : ℕ) :
    conv R (m+1) = coeffs R (m+1) + V a d * conv R m := by
  funext q p t r
  simp only [conv,coeffs,Function.iterate_succ_apply',EvenGrid.Positive.peel,coeff_add,coeff_C_zero,coeff_divX,
    EvenGrid.Positive.peel_coeff,V,Pi.add_apply,Pi.mul_apply,zero_add,add_comm 1 m]

theorem extract {D : B1 a d} {R : Tab a d} {L : Slot a d}
    (h : rational D R L = 0) (m : ℕ) : M D (L * conv R m) = 0 := by
  have h0 : rational D (EvenGrid.Positive.peel^[m] R) L = 0 := by
    induction m with
    | zero => exact h
    | succ m ih => rw [Function.iterate_succ_apply']; exact EvenGrid.Positive.peel_zero ih
  exact EvenGrid.Positive.init_zero h0

end
end Harborth.EvenGrid.Positive
end

/-! ### Basis -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

set_option maxHeartbeats 800000
open Module

open Classical in
theorem decode_full (e f : Powers) (hf : f.u < 2*d ∧ f.v < 2*d ∧ f.s < 2*a ∧ f.y < 2*a) :
    decode a d e (mono f) = if e = f then 1 else 0 := by
  have eq : decode a d e (mono f) =
      (∑ i, Common.Ordered.recover (u (a:=a) (d:=d)) e.u i * u i ^ f.u) *
      (∑ p, Common.Ordered.recover (s (a:=a) (d:=d)) e.s p * s p ^ f.s) *
      (∑ q, Common.Ordered.recover (u (a:=a) (d:=d)) e.v q * u q ^ f.v) *
      (∑ r, Common.Ordered.recover (s (a:=a) (d:=d)) e.y r * s r ^ f.y) := by
    rw [mul_assoc (_ : K a d) (_ : K a d) (∑ r, Common.Ordered.recover (s (a:=a) (d:=d)) e.y r * s r ^ f.y),mul_assoc]
    simp only [decode,LinearMap.coe_mk,AddHom.coe_mk,mono,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq,recover_power u_injective _ (by omega),recover_power s_injective _ (by omega),
    recover_power u_injective _ (by omega),recover_power s_injective _ (by omega)]
  cases e; cases f
  simp [Powers.mk.injEq,mul_ite]
  split_ifs <;> simp_all

theorem independent {I : Type} [Fintype I] (e : I → Powers)
    (he : Function.Injective e) (g : ∀ i, support a d (e i)) :
    LinearIndependent (K a d) (fun i => (mono (e i) : Slot a d)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have t := congrArg (decode a d (e i)) h
  rw [map_zero,map_sum,sum_eq_single i] at t
  · rw [map_smul,decode_full _ _ (by have := g i; unfold support at this; omega),
      if_pos rfl,smul_eq_mul,mul_one] at t
    exact t
  · intro j _ ne
    rw [map_smul,decode_full _ _ (by have := g j; unfold support at this; omega),
      if_neg (fun eq => ne (he eq.symm)),smul_zero]
  · simp

end
end Harborth.EvenGrid.Grid
end

/-! ### Central -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module
/-- The three central summands in (6.9), before the tests. -/
def core (a d : ℕ) (e : Powers) := e.s+2 ≤ a ∧ e.u < d ∧ e.y < a ∧ e.v+2 ≤ d
def fringeA (a d : ℕ) (e : Powers) := e.s+2 ≤ a ∧ e.u < d ∧ e.y < a ∧ e.v+1 = d
def fringeB (a d : ℕ) (e : Powers) := e.s+1 = a ∧ e.u < d ∧ e.y < a ∧ e.v+2 ≤ d

abbrev Rect (a d : ℕ) := Fin (a-1) × Fin d × Fin a × Fin (d-1)
def powers (z : Rect a d) : Powers := ⟨z.2.1.val,z.1.val,z.2.2.2.val,z.2.2.1.val⟩

theorem core_dim (a d : ℕ) :
    finrank (K a d) (spanOf (a:=a) (d:=d) (core a d)) = a*(a-1)*d*(d-1) := by
  have inj : Function.Injective (powers (a:=a) (d:=d)) := by
    rintro ⟨x,y,s,t⟩ ⟨x',y',s',t'⟩ h
    simp only [powers,Powers.mk.injEq,Fin.val_inj] at h
    simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
  have hi := independent powers inj (a:=a) (d:=d) (by
    rintro ⟨x,y,s,t⟩; simp only [support,powers]; omega)
  have eq : spanOf (a:=a) (d:=d) (core a d) =
      Submodule.span (K a d) (Set.range fun z : Rect a d => mono (powers z)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      unfold core at he
      exact Submodule.subset_span ⟨(⟨e.s,by omega⟩,⟨e.u,by omega⟩,
        ⟨e.y,by omega⟩,⟨e.v,by omega⟩),rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,y,s,t⟩,rfl⟩
      apply mon_mem; simp only [core,powers]; omega
  rw [eq,finrank_span_eq_card hi]
  simp only [Rect,Fintype.card_prod,Fintype.card_fin]
  ring

end
end Harborth.EvenGrid.Grid
end

/-! ### Select -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module
open Classical in
def select (a d : ℕ) (P : Powers → Prop) : Slot a d →ₗ[K a d] Slot a d :=
    ∑ e ∈ (((range (2*d) ×ˢ range (2*a) ×ˢ range (2*d) ×ˢ range (2*a)).image
      fun z => Powers.mk z.1 z.2.1 z.2.2.1 z.2.2.2).filter P),
      (decode a d e).smulRight (mono e)

open Classical in
theorem select_mono {e : Powers} (he : support a d e) (P : Powers → Prop) :
    select a d P (mono e) = if P e then mono e else 0 := by
  unfold support at he
  unfold select
  rw [LinearMap.sum_apply,sum_filter,sum_eq_single e]
  · simp only [LinearMap.smulRight_apply,decode_full (a:=a) (d:=d) _ e (by omega),if_true,one_smul]
  · intro f _ ne
    simp only [LinearMap.smulRight_apply,decode_full (a:=a) (d:=d) _ e (by omega),if_neg ne,zero_smul,ite_self]
  · intro bad
    exact False.elim (bad (mem_image.mpr ⟨(e.u,e.s,e.v,e.y),by
      simp only [mem_product,mem_range];omega,rfl⟩))

theorem disjoint {P Q : Powers → Prop}
    (hP : ∀ e, P e → support a d e) (hQ : ∀ e, Q e → support a d e)
    (sep : ∀ e, P e → Q e → False) :
    Disjoint (spanOf (a:=a) (d:=d) P) (spanOf Q) := by
  classical
  have left : spanOf P ≤ LinearMap.ker (select a d P - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,LinearMap.id_apply,select_mono (hP _ he),if_pos he,sub_self]
  have right : spanOf Q ≤ LinearMap.ker (select a d P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [select_mono (hQ _ he),if_neg (fun hp => sep _ hp he)]
  apply Submodule.disjoint_def.mpr
  intro v hv gv
  have l := LinearMap.mem_ker.mp (left hv)
  rw [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero] at l
  exact l.symm.trans (LinearMap.mem_ker.mp (right gv))

end
end Harborth.EvenGrid.Grid
end

/-! ### Center -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module
abbrev Space (a d : ℕ) := Submodule (K a d) (Slot a d)
abbrev coreSpace (a d : ℕ) : Space a d := spanOf (core a d)
abbrev ASpace (a d : ℕ) : Space a d := spanOf (fringeA a d)
abbrev BSpace (a d : ℕ) : Space a d := spanOf (fringeB a d)

theorem lift_span {P Q : Powers → Prop} (g : ∀ e, P e → Q e) :
    (spanOf (a:=a) (d:=d) P) ≤ spanOf Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  exact mon_mem _ (g _ he)

theorem core_support (a d : ℕ) : coreSpace a d ≤ spanOf (support a d) :=
  lift_span (by unfold core support; intros; omega)

theorem A_support (a d : ℕ) : ASpace a d ≤ spanOf (support a d) :=
  lift_span (by unfold fringeA support; intros; omega)

theorem B_support (a d : ℕ) : BSpace a d ≤ spanOf (support a d) :=
  lift_span (by unfold fringeB support; intros; omega)

theorem center_size {U V : Space a d} (h : U ≤ ASpace a d) (g : V ≤ BSpace a d) :
    finrank (K a d) (coreSpace a d ⊔ U ⊔ V : Space a d) =
      a*(a-1)*d*(d-1) + finrank (K a d) U + finrank (K a d) V := by
  have du : Disjoint (coreSpace a d) U := by
    refine Disjoint.mono_right h (disjoint ?_ ?_ ?_) <;>
      simp only [core,support,fringeA] <;> intros <;> omega
  have dv : Disjoint (coreSpace a d ⊔ U) V := by
    have l : coreSpace a d ⊔ U ≤ spanOf (fun e => core a d e ∨ fringeA a d e) :=
      sup_le (lift_span fun _ => Or.inl) (h.trans (lift_span fun _ => Or.inr))
    refine Disjoint.mono l g (disjoint ?_ ?_ ?_) <;>
      simp only [core,support,fringeA,fringeB] <;> intros <;> omega
  have e := Submodule.finrank_sup_add_finrank_inf_eq (coreSpace a d) U
  have f := Submodule.finrank_sup_add_finrank_inf_eq (coreSpace a d ⊔ U) V
  rw [du.eq_bot,finrank_bot,add_zero,coreSpace,core_dim] at e
  rw [dv.eq_bot,finrank_bot,add_zero,coreSpace,e] at f
  exact f

end
end Harborth.EvenGrid.Grid
end

/-! ### Form -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

def form (D : B1 a d) : Slot a d →ₗ[K a d] Slot a d →ₗ[K a d] K a d :=
  LinearMap.mk₂ _ (fun J L => target D (wz a d * J * flipMap a d L))
    (by intros; rw [mul_add,add_mul,map_add])
    (by intros; rw [mul_smul_comm,smul_mul_assoc,map_smul])
    (by intros; rw [map_add,mul_add,map_add])
    (by intros; rw [map_smul,mul_smul_comm,map_smul])

def perp (B : Slot a d →ₗ[K a d] Slot a d →ₗ[K a d] K a d) (S : Space a d) :
    Space a d where
  carrier := {J | ∀ L ∈ S, B J L = 0}
  add_mem' := by intro J L h g v hv; rw [map_add,LinearMap.add_apply,h _ hv,g _ hv,add_zero]
  zero_mem' := by intro v hv; rw [map_zero,LinearMap.zero_apply]
  smul_mem' := by intro c J h v hv; rw [map_smul,LinearMap.smul_apply,h _ hv,smul_zero]

def middleB (D : B1 a d) :=
  BSpace a d ⊓ perp (form D).flip (coreSpace a d ⊔ BSpace a d)
def middleA (D : B1 a d) :=
  ASpace a d ⊓ perp (form D) (coreSpace a d ⊔ ASpace a d ⊔ middleB D)

def center (D : B1 a d) := coreSpace a d ⊔ middleA D ⊔ middleB D

theorem center_support (D : B1 a d) : center D ≤ spanOf (support a d) :=
  sup_le (sup_le (core_support _ _) (inf_le_left.trans (A_support _ _)))
    (inf_le_left.trans (B_support _ _))

end
end Harborth.EvenGrid.Grid
end

/-! ### Products -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

set_option maxHeartbeats 500000

theorem free (D : B1 a d) (h : J ∈ coreSpace a d ⊔ BSpace a d)
    (g : L ∈ coreSpace a d ⊔ ASpace a d) : form D J L = 0 := by
  have h' : rev J ∈ spanOf (fun e => e.s < a ∧ e.u+2 ≤ d) := by
    apply rev_span
    refine (show coreSpace a d ⊔ BSpace a d ≤ _ from sup_le (lift_span ?_) (lift_span ?_)) h
    all_goals simp only [core,fringeB,Powers.flip]; intros; omega
  have g' : L ∈ spanOf (fun e => e.s+2 ≤ a ∧ e.u < d) := by
    refine (show coreSpace a d ⊔ ASpace a d ≤ _ from sup_le (lift_span ?_) (lift_span ?_)) g
    all_goals simp only [core,fringeA]; intros; omega
  change Common.Ordered.H D (rev (wz a d * J * rev L)) = 0
  have eq : rev (wz a d * J * rev L) = wz a d * rev J * L := by
    funext i p q r; simp only [wz,rev,Pi.mul_apply]; ring
  rw [eq]
  refine bilinear _ ?_ h' g'
  intro e he f hf
  have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : Common.Ordered.H D (mono (shiftP e f i j)) = 0 := by
    apply via_cyclic; simp only [short,shiftP]; omega
  rw [four_terms,map_add,map_add,map_add,t 0 0 (by decide) (by decide),t 0 1 (by decide) (by decide),
    t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide)]
  simp

theorem B_test (hy : L ∈ middleB D) (hx : J ∈ coreSpace a d ⊔ BSpace a d) :
    form D J L = 0 := by
  have h : (form D).flip L J = 0 := hy.2 J hx
  rw [LinearMap.flip_apply] at h
  exact h

theorem A_test (hx : J ∈ middleA D) (hy : L ∈ coreSpace a d ⊔ ASpace a d ⊔ middleB D) :
    form D J L = 0 := hx.2 L hy

theorem center_tests (h : J ∈ center D) (g : L ∈ center D) :
    form D J L = 0 := by
  have hg : L ∈ coreSpace a d ⊔ ASpace a d ⊔ middleB D :=
    (show center D ≤ coreSpace a d ⊔ ASpace a d ⊔ middleB D from
      sup_le_sup (sup_le_sup le_rfl inf_le_left) le_rfl) g
  have hl : coreSpace a d ⊔ BSpace a d ≤ LinearMap.ker ((form D).flip L) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.flip_apply]
    apply LinearMap.mem_ker.mp
    have l : coreSpace a d ⊔ ASpace a d ⊔ middleB D ≤ LinearMap.ker (form D x) := by
      refine sup_le ?_ ?_
      · intro y hy
        exact LinearMap.mem_ker.mpr (free D hx hy)
      · intro y hy
        exact LinearMap.mem_ker.mpr (B_test hy hx)
    exact l hg
  have hr : middleA D ≤ LinearMap.ker ((form D).flip L) := by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.flip_apply]
    exact A_test hx hg
  have sub : center D ≤ LinearMap.ker ((form D).flip L) :=
    sup_le (sup_le (le_sup_left.trans hl) hr) (inf_le_left.trans (le_sup_right.trans hl))
  simpa only [LinearMap.flip_apply] using LinearMap.mem_ker.mp (sub h)

end
end Harborth.EvenGrid.Grid
end

/-! ### Swap -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

def swapX (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun J := fun i p q r => J i r q p
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def high (e : Powers) : Powers := ⟨e.u,e.y,e.v,e.s⟩
theorem hi_mono (e : Powers) : swapX a d (mono e) = mono (high e) := by
  funext i p q r
  change mono e i r q p = _
  simp only [mono,high]; ring

def GSpace (a d : ℕ) := (BSpace a d).map (swapX a d)

theorem hi_support (a d : ℕ) : GSpace a d ≤ coreSpace a d ⊔ BSpace a d := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [hi_mono]
  unfold fringeB at he
  by_cases t : e.y+1 = a
  · apply Submodule.mem_sup_right
    apply mon_mem; simp only [fringeB,high]; omega
  · apply Submodule.mem_sup_left
    apply mon_mem; simp only [core,high]; omega

theorem gdim (a d : ℕ) : Module.finrank (K a d) (GSpace a d) =
    Module.finrank (K a d) (BSpace a d) := by
  refine (Submodule.equivMapOfInjective (swapX a d) ?_ (BSpace a d)).finrank_eq.symm
  intro f g h
  exact congrArg (swapX a d) h

end
end Harborth.EvenGrid.Grid
end

/-! ### BHigh -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

theorem via_form (D : B1 a d) (J L : Slot a d) :
    form D J L = Common.Ordered.H D (wz a d * rev J * L) := by
  change Common.Ordered.H D (rev (wz a d * J * rev L)) = _
  congr 1
  funext i p q r; simp only [wz,rev,Pi.mul_apply]; ring

theorem B_high (D : B1 a d) (g : L ∈ BSpace a d)
    (v : ∀ G ∈ GSpace a d, form D G L = 0) : L ∈ middleB D := by
  refine ⟨g,?_⟩
  have k : spanOf (fun e => core a d e ∨ fringeB a d e) ≤ LinearMap.ker ((form D).flip L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.flip_apply]
    unfold core fringeB at he
    by_cases h : e.y+1 = a
    · refine v _ ⟨mono (high e),mon_mem _ ?_,?_⟩
      · simp only [fringeB,high]; omega
      · rw [hi_mono]; rfl
    have h' : rev (mono (a:=a) (d:=d) e) ∈ spanOf (low a d) := by
      rw [rev_mono]
      apply mon_mem; simp only [low,Powers.flip]; omega
    rw [via_form]
    refine bilinear _ ?_ h' g
    intro x hx y hy
    have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : Common.Ordered.H D (mono (shiftP x y i j)) = 0 := by
      apply via_cyclic; unfold low at hx; unfold fringeB at hy
      simp only [short,shiftP]; omega
    rw [four_terms,map_add,map_add,map_add,t 0 0 (by decide) (by decide),t 0 1 (by decide) (by decide),
      t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide)]
    simp
  have j : coreSpace a d ⊔ BSpace a d ≤ spanOf (fun e => core a d e ∨ fringeB a d e) :=
    sup_le (lift_span fun _ => Or.inl) (lift_span fun _ => Or.inr)
  intro x hx
  exact LinearMap.mem_ker.mp (k (j hx))

end
end Harborth.EvenGrid.Grid
end

/-! ### FreeTarget -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
theorem free (D : B1 a d) {e : Powers} (he : short a d e.y e.v) :
    M D (mono e) = 0 := by
  let N : Kernel (K a d) a d := fun p q r t => bit D p q (.inl r) + bit D p q (.inr t)
  have e' : M D (mono e) = pair N (mon s u e.s e.u) (mon s u e.y e.v) := by
    rw [← mono_sum]
    simp only [M,LinearMap.coe_mk,AddHom.coe_mk,w,N,mul_assoc]
  rw [e']
  unfold pair applyGrid
  apply sum_eq_zero; intro p _
  apply sum_eq_zero; intro q _
  apply mul_eq_zero_of_right
  exact separated (mon_cycle s_injective u_injective he.1 he.2)
    (fun r => bit D p q (.inl r)) (fun t => bit D p q (.inr t))

theorem product_free (D : B1 a d) {J L : Slot a d} {P Q : Powers → Prop}
    (hj : J ∈ spanOf P) (hl : L ∈ spanOf Q)
    (hyp : ∀ e, P e → ∀ f, Q f → short a d (e.y+f.y) (e.v+f.v)) : M D (J * L) = 0 := by
  have hr : rev L ∈ spanOf (fun f => Q f.flip) := rev_span hl
  suffices h : M D (1 * J * rev (rev L)) = 0 by rw [one_mul] at h;exact h
  refine Grid.test 1 (M D) ?_ hj hr
  intro e he f hf
  rw [one_mul,rev_mono]
  have eq : (mono e * mono f.flip : Slot a d) =
      mono ⟨e.u+f.flip.u,e.s+f.flip.s,e.v+f.flip.v,e.y+f.flip.y⟩ := by
    funext q p t r; simp only [Pi.mul_apply,mono,pow_add];ring
  rw [eq]
  exact free D (hyp e he f.flip hf)

theorem via (D : B1 a d) (J L : Slot a d) :
    M D (wz a d * J * rev L) = Grid.form D J L := by
  rw [Grid.via_form]
  change M D _ = viaSum D (wz a d * rev J * L)
  simp only [M,LinearMap.coe_mk,AddHom.coe_mk,viaSum,rev,wz,Pi.mul_apply,w,bit,Path.via]
  conv_rhs =>
    arg 2; ext
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro p _
  conv_rhs =>
    arg 2;ext
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro t _
  by_cases x : p = r
  · subst r; simp [CharTwo.add_self_eq_zero]
  by_cases y : q = t
  · subst t; simp [CharTwo.add_self_eq_zero]
  rw [D.separate (.inr (.inl r)) (.inl (p,q)) (by simp [Common.ends,x]),
      D.separate (.inr (.inr t)) (.inl (p,q)) (by simp [Common.ends,y])]
  ring

end
end Harborth.EvenGrid.Positive
end

/-! ### Half -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

set_option maxHeartbeats 1200000

theorem half_mask (D : B1 a d) (h : J ∈ spanOf (support a d)) :
    R D (wu a d * J * rev J) = target D (wz a d * J * rev J) := by
  have z : defect D (wu a d * J * rev J) = 0 := by
    refine test (wu a d) (defect D) ?_ h h
    intro e he f hf
    have m : wu a d * mono e * rev (mono f) =
        mono (shiftP e f.flip 1 0) + mono (shiftP e f.flip 1 1) := by
      rw [rev_mono]
      funext i p q r
      simp only [wu,Pi.mul_apply,Pi.add_apply,mono,shiftP,pow_add,Nat.sub_zero,
        Nat.sub_self,pow_zero,pow_one]
      ring
    rw [m,map_add,shift_zero D he hf 1 0 (by decide) (by decide),
      shift_zero D he hf 1 1 (by decide) (by decide),add_zero]
  rw [defect,LinearMap.sub_apply,sub_eq_zero,LinearMap.add_apply] at z
  rw [z]
  change Common.Ordered.H D _ + Common.Ordered.H D (rev (wu a d * J * rev J)) = Common.Ordered.H D (rev (wz a d * J * rev J))
  rw [← map_add]
  congr 1
  funext i p q r
  simp only [wu,wz,rev,Pi.add_apply,Pi.mul_apply]
  ring

end
end Harborth.EvenGrid.Grid
end

/-! ### Free -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

set_option maxHeartbeats 500000

theorem free_column (h : J ∈ spanOf (support a d)) (i : A d) :
    moment i 1 0 (J * rev J) = 0 := by
  suffices moment i 1 0 (1 * J * rev J) = 0 by simpa only [one_mul] using this
  refine test 1 (moment i 1 0) ?_ h h
  intro e he f hf
  have hz := double_power (s_injective (a:=a) (d:=d)) (s_injective (a:=a) (d:=d))
    (b:=e.s+f.y+1) (c:=e.y+f.s) (by rw [Fintype.card_fin]; unfold support at he hf; omega)
  rw [moment_eval,← mul_zero (u (a:=a) i ^ e.u * u (a:=a) i ^ e.v * u (a:=a) i ^ f.u * u (a:=a) i ^ f.v),← hz]
  simp only [sum_mul]
  simp only [one_mul,mul_sum,mono,Pi.mul_apply,rev,pow_add,pow_one,pow_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem off_column (h : J ∈ spanOf (support a d)) (i : A d) :
    (∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r *
      (s p * (J i p i r * J i r i p))) =
    ∑ p, weight s p ^ 2 * s p * J i p i p ^ 2 := by
  have z := free_column h i
  rw [moment_eval] at z
  conv at z =>
    lhs; arg 2; ext r
    rw [← sum_erase_add _ _ (mem_univ r)]
  rw [sum_add_distrib,CharTwo.add_eq_zero] at z
  refine Eq.trans ?_ (z.trans ?_)
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      simp only [Pi.mul_apply,rev]; ring
  · exact sum_congr rfl fun _ _ => by simp only [Pi.mul_apply,rev]; ring

end
end Harborth.EvenGrid.Grid
end

/-! ### Column -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

theorem column (h : J ∈ spanOf (support a d)) (hv : Vanish D J) :
    R D (wu a d * J * rev J) = ∑ i, weight u i ^ 2 * u i *
      ∑ p, weight s p ^ 2 * s p * J i p i p ^ 2 := by
  change slotSum D _ = _
  unfold slotSum
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← off_column h i,← column_swap D i (fun p r => s p * (J i p i r * J i r i p)),mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← sum_erase_add _ _ (mem_univ p),mul_sum]
  simp only [Pi.mul_apply,wu,CharTwo.add_self_eq_zero,zero_mul,mul_zero,sum_const_zero,add_zero]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_eq_single i]
  · simp only [rev]; ring
  · intro q _ hq
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (D.R (.inl (p,i)) (.inl (r,q))) with e|e
    · simp [Common.Path.entry,e]
    · rw [hv i p q r (mem_erase.mp hr).1.symm (Ne.symm hq) e]; ring
  · simp

end
end Harborth.EvenGrid.Grid
end

/-! ### Diagonal -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Harborth.Brackets Harborth.Tournaments
theorem diagonal (h : J ∈ spanOf (support a d)) (hv : Vanish D J)
    (ht : target D (wz a d * J * rev J) = 0) (i : A d) (p : A a) :
    J i p i p = 0 := by
  obtain ⟨δ,hδ⟩ := velocity (fun v : T a d ⊕ T a d =>
    if Sum.inl (Sum.inr i) = v then 1 else 0)
  obtain ⟨η,hη⟩ := velocity (fun v : T a d ⊕ T a d =>
    if Sum.inl (Sum.inl p) = v then 1 else 0)
  have du (j : A d) : δ (u j) = if i = j then 1 else 0 := by
    change δ (variableNode (.inl (.inr j))) = _
    simp [hδ]
  have ds (r : A a) : δ (s r) = 0 := by
    change δ (variableNode (.inl (.inl r))) = _
    simp [hδ]
  have es (r : A a) : η (s r) = if p = r then 1 else 0 := by
    change η (variableNode (.inl (.inl r))) = _
    simp [hη]
  have z := half_mask D h
  rw [ht, column h hv] at z
  have e := congrArg δ z
  simp only [map_sum,map_zero,velocity_mul δ,d_sq,du,ds,mul_zero,zero_add,add_zero,sum_const_zero,
    mul_ite,mul_one,Finset.sum_ite_eq,mem_univ,if_true] at e
  have t := congrArg η e
  simp only [map_sum,map_zero,velocity_mul η,d_sq,es,mul_zero,zero_add,add_zero,
    mul_ite,mul_one,Finset.sum_ite_eq,mem_univ,if_true] at t
  simpa [weight_nonzero u_injective,weight_nonzero s_injective] using t

end
end Harborth.EvenGrid.Grid
end

/-! ### Eval -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap Harborth.Detectors
set_option maxHeartbeats 500000

def atPair (J : Slot a d) (z : Pair a d) := J z.1.2 z.1.1 z.2.2 z.2.1

def ordered (D : B1 a d) : Slot a d →ₗ[K a d] Values D where
  toFun J := (fun z => atPair J z.val,fun z => atPair J z.val.swap)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem ordered_pair (D : B1 a d) (J L : Slot a d) :
    pairing D (ordered D J) (ordered D L) = R D (wz a d * J * rev L) := by
  have t : pairing D (ordered D J) (ordered D L) =
      onBoth D (fun z => atPair J z * atPair L z.swap) := by
    rw [both,← sum_attach]
    simp [pairing]
    rfl
  rw [t]
  change onBoth D _ = slotSum D _
  simp only [onBoth,Fintype.sum_prod_type,scale,atPair,Prod.swap_prod_mk,
    slotSum,Common.Path.entry,Pi.mul_apply,wz,rev]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem vanishes (e : ordered D J = 0) : Vanish D J := by
  intro i p q r h g bit
  rcases lt_or_gt_of_ne h with u|u
  · let z : ↥(crossings D) := ⟨((p,i),(r,q)),mem_filter.mpr ⟨mem_univ _,u,g,bit⟩⟩
    exact congrFun (congrArg Prod.fst e) z
  · have w := D.separate (.inl (p,i)) (.inl (r,q)) (by simp [Common.ends,Ne.symm h,Ne.symm g])
    let z : ↥(crossings D) := ⟨((r,q),(p,i)),mem_filter.mpr ⟨mem_univ _,u,g.symm,w.symm.trans bit⟩⟩
    exact congrFun (congrArg Prod.snd e) z

theorem zero_pair (h : J ∈ spanOf (support a d)) (g : L ∈ spanOf (support a d))
    (t : target D (wz a d * J * rev L) = 0) (u : target D (wz a d * L * rev J) = 0) :
    pairing D (ordered D J) (ordered D L) = 0 := by
  rw [ordered_pair,mask D h g,t,add_zero]
  have e : wz a d * J * rev L = rev (wz a d * L * rev J) := by
    funext i p q r
    simp only [wz,rev,Pi.mul_apply]; ring
  rw [e]
  exact u

end
end Harborth.EvenGrid.Grid
end

/-! ### Dual -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap
set_option maxHeartbeats 500000
def dualTest (D : B1 a d) : BSpace a d →ₗ[K a d] Dual (K a d) (GSpace a d) :=
  LinearMap.mk₂ _ (fun l x => form D x.val l.val)
    (by intros; rw [Submodule.coe_add,map_add])
    (by intros; rw [Submodule.coe_smul_of_tower,map_smul])
    (by intros; rw [Submodule.coe_add,map_add,LinearMap.add_apply])
    (by intros; rw [Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply])

theorem b_bound (D : B1 a d) :
    finrank (K a d) (range (dualTest D)).dualCoannihilator ≤
      finrank (K a d) (middleB D) := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (range (dualTest D))
  have g := (dualTest D).finrank_range_add_finrank_ker
  rw [gdim] at h
  have e := Nat.add_left_cancel (h.trans g.symm)
  rw [e]
  let f := (BSpace a d).subtype.domRestrict (ker (dualTest D))
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [← finrank_range_of_inj inj]
  apply Submodule.finrank_mono
  rintro _ ⟨l,rfl⟩
  apply B_high D l.val.property
  intro G hG
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp l.property) ⟨G,hG⟩

end
end Harborth.EvenGrid.Grid
end

/-! ### Middle -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap
set_option maxHeartbeats 500000

/-- The two projections of the regular solutions. The low tests are (5.2)
in the central box, and the high tests are equation (5.7). -/
structure LevelZero (D : B1 a d) (V : Type) [AddCommGroup V] [Module (K a d) V] where
  X : V →ₗ[K a d] Slot a d
  Y : V →ₗ[K a d] GSpace a d
  sep : ∀ x, X x = 0 → Y x = 0 → x = 0
  box : ∀ x, X x ∈ ASpace a d
  low : ∀ x L, L ∈ coreSpace a d ⊔ ASpace a d → form D (X x) L = 0
  high : ∀ x L, L ∈ BSpace a d → form D (X x + (Y x).val) L = 0

variable {V : Type} [AddCommGroup V] [Module (K a d) V] (m : LevelZero D V)

theorem LevelZero.image (x : V) : m.X x ∈ middleA D := by
  refine ⟨m.box x,?_⟩
  have le : coreSpace a d ⊔ ASpace a d ⊔ middleB D ≤ ker (form D (m.X x)) := by
    refine sup_le ?_ ?_
    · intro l hl
      exact LinearMap.mem_ker.mpr (m.low x l hl)
    · intro l hl
      apply LinearMap.mem_ker.mpr
      have t := m.high x l hl.1
      rw [map_add,LinearMap.add_apply,B_test hl (hi_support _ _ (m.Y x).property),add_zero] at t
      exact t
  intro l hl
  exact LinearMap.mem_ker.mp (le hl)

theorem LevelZero.zero (x : V) (h : m.X x = 0) :
    m.Y x ∈ (range (dualTest D)).dualCoannihilator := by
  apply (Submodule.mem_dualCoannihilator _).mpr
  rintro _ ⟨l,rfl⟩
  have g := m.high x l l.property
  rw [h,zero_add] at g
  exact g

theorem LevelZero.bound [FiniteDimensional (K a d) V] (m : LevelZero D V) :
    finrank (K a d) V ≤ finrank (K a d) (middleA D) + finrank (K a d) (middleB D) := by
  rw [← m.X.finrank_range_add_finrank_ker]
  apply Nat.add_le_add
  · apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    exact m.image x
  · let f := m.Y.domRestrict (ker m.X)
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x h
      exact Subtype.ext (m.sep x (LinearMap.mem_ker.mp x.property) h)
    rw [← finrank_range_of_inj inj]
    refine le_trans (Submodule.finrank_mono ?_) (b_bound D)
    rintro _ ⟨x,rfl⟩
    exact m.zero x (LinearMap.mem_ker.mp x.property)

end
end Harborth.EvenGrid.Grid
end
