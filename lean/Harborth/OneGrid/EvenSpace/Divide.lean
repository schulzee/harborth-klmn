import Harborth.OneGrid.EvenSpace.Point
import Harborth.OneGrid.EvenSpace.Free

/-!
# One grid: the first space for an even grid: Divide
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: Residues, Scaled, Moments, Interp, Low, High, Divide, P, Fold, Projections, Read, Peak, Row,
Col, Both, Tests. Last result: `high_box`.
-/

/-! ### Residues -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j}

theorem lead_eval (h : EvenGrid.Special.Normal f v) (p r : A a) (q t : A d) :
    Red (EvenGrid.Special.value f p q (.inl r)) (lead v q p t r) := by
  simp only [lead,Finset.sum_apply]
  apply Red.sum; intro i _
  have z := ((((h i).mul ((Red.const (s p)).pow i.1.val)).mul
    ((Red.const (u q)).pow i.2.1.val)).mul ((Red.const (s r)).pow i.2.2.val)).mul
      (eps_red.pow (i.2.2.val-a))
  convert z using 1
  · change f i * emb a d (s p) ^ i.1.val * emb a d (u q) ^ i.2.1.val *
      (eps (K a d) * emb a d (s r)) ^ i.2.2.val = _
    have eq : eps (K a d)^i.2.2.val =
        eps (K a d) ^ min i.2.2.val a * eps (K a d)^(i.2.2.val-a) := by
      rw [← pow_add,show min i.2.2.val a + (i.2.2.val-a) = i.2.2.val by omega]
    rw [mul_pow,eq]; unfold emb; ring
  by_cases m : i.2.2.val ≤ a
  · simp [m,mono,Nat.sub_eq_zero_of_le m]; ring
  simp [m,zero_pow (by omega : i.2.2.val-a ≠ 0)]

theorem wide_eval (h : EvenGrid.Special.Normal f v) (p r : A a) (q t : A d) :
    Red (eps (K a d)^a * emb a d (u t) ^ (a+d-1) * EvenGrid.Special.value f p q (.inr t))
      (wide v q p t r) := by
  simp only [wide,Finset.sum_apply,EvenGrid.Special.value,mul_sum]
  apply Red.sum; intro i _
  have z := ((((h i).mul ((Red.const (s p)).pow i.1.val)).mul
    ((Red.const (u q)).pow i.2.1.val)).mul ((Red.const (u t)).pow (a+d-1-i.2.2.val))).mul
      (eps_red.pow (a-i.2.2.val))
  have k := i.2.2.isLt
  convert z using 1
  · change eps (K a d)^a * emb a d (u t) ^ (a+d-1) *
        (f i * emb a d (s p) ^ i.1.val * emb a d (u q) ^ i.2.1.val *
        (emb a d (u t))⁻¹ ^ i.2.2.val) = _
    have nz := (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne t)
    rw [inv_pow,pow_sub₀ _ nz (by omega : i.2.2.val ≤ a+d-1)]
    have eq : eps (K a d)^a = eps (K a d) ^ min i.2.2.val a * eps (K a d)^(a-i.2.2.val) := by
      rw [← pow_add,show min i.2.2.val a + (a-i.2.2.val) = a by omega]
    rw [eq]; unfold emb; ring
  by_cases m : a ≤ i.2.2.val
  · simp [m,mono,Nat.sub_eq_zero_of_le m]; ring
  simp [m,zero_pow (by omega : a-i.2.2.val ≠ 0)]

end
end Harborth.EvenGrid.Special
end

/-! ### Scaled -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j} {n h : ℕ}

theorem scale_a (k : EvenGrid.Special.Normal f v) (lo : 2*a-1 ≤ n+h) (p r : A a) (q : A d) :
    Red (eps (K a d)^n * (weight labA (.inl r) * labA (.inl r)^h * EvenGrid.Special.value f p q (.inl r)))
      (uProd a d * 0^(n+h-(2*a-1)) * (weight s r * s r ^ h * lead v q p q r)) := by
  have z := (((eps_red.pow (n+h-(2*a-1))).mul (leadA (d:=d) r)).mul
    ((Red.const (s r)).pow h)).mul (EvenGrid.Special.lead_eval k p r q q)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel lo,pow_add] at z
  convert z using 1
  · simp only [labA,Sum.elim_inl,mul_pow,emb];ring
  ring

theorem scale_b (k : EvenGrid.Special.Normal f v) (lo : a ≤ n) (hh : h ≤ a+d-1) (p : A a) (q t : A d) :
    Red (eps (K a d)^n * (weight labA (.inr t) * labA (.inr t)^h * EvenGrid.Special.value f p q (.inr t)))
      (uProd a d * 0^(n-a) * (weight u t * u t ^ (a+d-1-h) * wide v q p t p)) := by
  have z := (((eps_red.pow (n-a)).mul (leadB (a:=a) t)).mul
    (((Red.const (u t)).inv (u_ne t)).pow (h+(a+d-1)))).mul (EvenGrid.Special.wide_eval k p p q t)
  convert z using 1
  · change eps (K a d)^n * (weight labA (.inr t) * (emb a d (u t))⁻¹ ^ h *
        EvenGrid.Special.value f p q (.inr t)) = _
    rw [pow_add _ h,inv_pow _ (a+d-1)]
    conv_lhs => lhs; rw [← Nat.sub_add_cancel lo,pow_add]
    have nz := (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne t)
    field_simp
  rw [inv_pow,← mul_assoc,← mul_assoc]
  have eq : u (a:=a) t ^ (2*(a+d)-2) * (u t ^ (h+(a+d-1)))⁻¹ = u t ^ (a+d-1-h) := by
    rw [← pow_sub₀ _ (u_ne t) (by omega),show 2*(a+d)-2-(h+(a+d-1))=a+d-1-h by omega]
  rw [← eq];ring

end
end Harborth.EvenGrid.Special
end

/-! ### Moments -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j} {n h : ℕ}
def atA (D : B1 a d) (P : Slot a d) (e g h : ℕ) :=
  ∑ p : A a, ∑ q : A d, ∑ r : A a,
    EvenGrid.Special.base D (.inl r) p q e g * (weight s r * s r ^ h * P q p q r)
def atB (D : B1 a d) (P : Slot a d) (e g h : ℕ) :=
  ∑ p : A a, ∑ q : A d, ∑ t : A d,
    EvenGrid.Special.base D (.inr t) p q e g * (weight u t * u t ^ h * P q p t p)

theorem raw_red (D : B1 a d) (k : EvenGrid.Special.Normal f v) (lo : a ≤ n)
    (hi : 2*a-1 ≤ n+h) (hh : h ≤ a+d-1) (e g : ℕ) :
    Red (eps (K a d)^n * EvenGrid.Special.raw D f e g h)
      (uProd a d * 0^(n+h-(2*a-1)) * EvenGrid.Special.atA D (lead v) e g h +
       uProd a d * 0^(n-a) * EvenGrid.Special.atB D (wide v) e g (a+d-1-h)) := by
  simp only [EvenGrid.Special.raw,EvenGrid.Special.atA,EvenGrid.Special.atB,mul_sum,Fintype.sum_sum_type,mul_add,sum_add_distrib]
  apply Red.add
  · apply Red.sum; intro p _
    apply Red.sum; intro q _
    apply Red.sum; intro r _
    have z := (Red.const (EvenGrid.Special.base D (.inl r) p q e g)).mul (scale_a k hi p r q)
    convert z using 1
    · rw [mul_left_comm]
    ring
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  apply Red.sum; intro t _
  have z := (Red.const (EvenGrid.Special.base D (.inr t) p q e g)).mul (scale_b k lo hh p q t)
  convert z using 1
  · rw [mul_left_comm]
  ring

end
end Harborth.EvenGrid.Special
end

/-! ### Interp -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

abbrev High (a : ℕ) := Fin a × Fin (a+1)

theorem interpolate {Z : Type} [Field Z] {v : A a → Z} (hv : Function.Injective v)
    (nz : ∀ i, v i ≠ 0) (ha : 0 < a) (b : ℕ) (f : A a → Z) :
    ∃ c : EvenGrid.Special.High a → Z, ∀ p,
      f p = ∑ i, c i * (v p ^ i.1.val * (v p)⁻¹ ^ (b+i.2.val)) := by
  let M : Matrix (A a) (EvenGrid.Special.High a) Z :=
    Matrix.of fun p i => v p ^ i.1.val * (v p)⁻¹ ^ (b+i.2.val)
  have inj : Function.Injective Mᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro d hd
    have h := vanish_rect hv nz (m:=a) (l:=a+1) ha (by omega) (by omega)
      (fun i => (v i)⁻¹ ^ b * d i) (by
        intro i j
        have z := congrFun hd (i,j)
        simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,M,of_apply,pow_add,
          Pi.zero_apply] at z
        rw [← z]
        apply sum_congr rfl;intro p _
        ring)
    exact funext fun p => (mul_eq_zero.mp (show (v p)⁻¹ ^ b * d p = 0 from congrFun h p)).resolve_left
      (pow_ne_zero _ (inv_ne_zero (nz p)))
  have full : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change M.rank = _
    rw [← rank_transpose,Matrix.rank,finrank_range_of_inj inj]
  obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp full f
  refine ⟨c,fun p => ?_⟩
  rw [← hc]
  exact sum_congr rfl fun i _ => mul_comm _ _

end
end Harborth.EvenGrid.Special
end

/-! ### Low -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j} {D : B1 a d} {e g h : ℕ}

theorem low_eq (hf : f ∈ specA D j) (hd : 0 < d)
    (he : e < a+j) (hg : g < d+j) (hh : h < a-1) :
    ∃ c : EvenGrid.Special.High d → K a d, EvenGrid.Special.raw D f e g h =
      ∑ i, emb a d (c i) * EvenGrid.Special.raw D f e i.1.val (a-1+i.2.val) := by
  obtain ⟨w,eq⟩ := raw_rhs hf
  obtain ⟨c,hc⟩ := EvenGrid.Special.interpolate (u_injective (a:=a) (d:=d)) u_ne hd (a-1)
    (fun p => u p ^ g * (u p)⁻¹ ^ h)
  refine ⟨c,?_⟩
  have eq' (i : EvenGrid.Special.High d) := eq ⟨e,he⟩ ⟨i.1.val,by omega⟩ ⟨a-1+i.2.val,by omega⟩
  simp only at eq'
  rw [eq ⟨e,he⟩ ⟨g,hg⟩ ⟨h,by omega⟩]
  simp only [eq',mul_sum]
  rw [sum_comm (γ:=EvenGrid.Special.High d)]
  apply sum_congr rfl; intro p _
  have z := congrArg (emb a d) (hc p)
  simp only [map_mul,map_pow,map_inv₀,map_sum] at z
  rw [z,sum_mul]
  apply sum_congr rfl;intro i _
  ring

theorem low_test (hf : f ∈ specA D j) (k : EvenGrid.Special.Normal f v) (hd : 0 < d)
    (he : e < a+j) (hg : g < d+j) (hh : h < a-1) : EvenGrid.Special.atA D (lead v) e g h = 0 := by
  obtain ⟨c,eq⟩ := EvenGrid.Special.low_eq hf hd he hg hh
  let n := 2*a-1-h
  have na : a < n := by unfold n; omega
  have top (i : EvenGrid.Special.High d) : Red
      (eps (K a d)^n * EvenGrid.Special.raw D f e i.1.val (a-1+i.2.val)) 0 := by
    have z := EvenGrid.Special.raw_red (n:=n) (h:=a-1+i.2.val) D k (by omega) (by omega) (by omega) e i.1.val
    simpa [zero_pow (by omega : n-a ≠ 0),
      zero_pow (by omega : n+(a-1+i.2.val)-(2*a-1) ≠ 0)] using z
  have z := EvenGrid.Special.raw_red (n:=n) (h:=h) D k (by omega) (by unfold n;omega) (by omega) e g
  have t : Red (eps (K a d)^n * EvenGrid.Special.raw D f e g h) 0 := by
    rw [eq,mul_sum]
    have r : Red (∑ i, eps (K a d)^n * (emb a d (c i) * EvenGrid.Special.raw D f e i.1.val (a-1+i.2.val)))
        (∑ _ : EvenGrid.Special.High d, (0 : K a d)) := by
      apply Red.sum;intro i _
      rw [mul_left_comm]
      simpa using (Red.const (c i)).mul (top i)
    simpa using r
  have hz := (z.add t).eq_zero (CharTwo.add_self_eq_zero _)
  simpa [zero_pow (by omega : n-a ≠ 0),show n+h-(2*a-1)=0 by unfold n;omega,uProd_ne] using hz

end
end Harborth.EvenGrid.Special
end

/-! ### High -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {f : Vec a d j} {v : Small a d j} {D : B1 a d} {e g h : ℕ}

theorem high_eq (hf : f ∈ specA D j) (ha : 0 < a) (he : e < a+j)
    (hg : g+1 < d+j) (hh : h < d) :
    EvenGrid.Special.raw D f e (g+1) (a+d-1-h) = EvenGrid.Special.raw D f e g (a+d-1-h-1) := by
  obtain ⟨c,eq⟩ := raw_rhs hf
  rw [eq ⟨e,he⟩ ⟨g+1,hg⟩ ⟨a+d-1-h,by omega⟩,
    eq ⟨e,he⟩ ⟨g,by omega⟩ ⟨a+d-1-h-1,by omega⟩]
  apply sum_congr rfl;intro p _
  simp only
  have nz := (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne p)
  rw [pow_succ,show a+d-1-h=a+d-1-h-1+1 by omega,pow_succ _ (a+d-1-h-1),
    Nat.add_sub_cancel]
  field_simp

def eta (a d : ℕ) : Slot a d := fun i _ q _ => u i + u q

theorem atB_eta (D : B1 a d) (P : Slot a d) (e g h : ℕ) :
    EvenGrid.Special.atB D (eta a d * P) e g h = EvenGrid.Special.atB D P e (g+1) h + EvenGrid.Special.atB D P e g (h+1) := by
  simp only [EvenGrid.Special.atB,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro t _
  simp only [Pi.mul_apply,eta,EvenGrid.Special.base,pow_succ]; ring

theorem high_test (hf : f ∈ specA D j) (k : EvenGrid.Special.Normal f v) (ha : 0 < a) (he : e < a+j)
    (hg : g+1 < d+j) (hh : h < d) :
    (if h+1=d then EvenGrid.Special.atA D (lead v) e g (a-1) else 0) + EvenGrid.Special.atB D (eta a d * wide v) e g h = 0 := by
  have r := EvenGrid.Special.raw_red (n:=a) (h:=a+d-1-h) D k le_rfl (by omega) (by omega) e (g+1)
  have t := EvenGrid.Special.raw_red (n:=a) (h:=a+d-1-h-1) D k le_rfl (by omega) (by omega) e g
  rw [EvenGrid.Special.high_eq hf ha he hg hh] at r
  have z := (r.add t).eq_zero (CharTwo.add_self_eq_zero _)
  simp only [Nat.sub_self,pow_zero,mul_one,zero_pow (by omega : a+(a+d-1-h)-(2*a-1) ≠ 0),
    mul_zero,zero_mul,zero_add,show a+d-1-(a+d-1-h) = h by omega,
    show a+d-1-(a+d-1-h-1) = h+1 by omega] at z
  rw [atB_eta]
  apply (mul_eq_zero.mp (show uProd a d * _ = 0 from ?_)).resolve_left uProd_ne
  by_cases eq : h+1=d
  · rw [if_pos eq]
    rw [show a+d-1-h-1=a-1 by omega,show a+(a-1)-(2*a-1)=0 by omega,pow_zero,mul_one] at z
    rw [← z];ring
  rw [if_neg eq]
  rw [zero_pow (by omega : a+(a+d-1-h-1)-(2*a-1) ≠ 0),mul_zero,zero_mul,zero_add] at z
  simpa only [mul_add,zero_add] using z

end
end Harborth.EvenGrid.Special
end

/-! ### Divide -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path
def xi (a d : ℕ) : Slot a d := fun _ p _ r => s p + s r

def quot (a d y : ℕ) : ℕ → ℕ → Slot a d
  | 0, _ => 0
  | x+1, t => if t < a then mono ⟨y,x,0,t⟩ + quot a d y x (t+1) else 0

theorem quot_box {x y t : ℕ} (hx : x < a-j) (hy : y < d-j) :
    quot a d y x t ∈ spanOf (fun e => e.s+j+2 ≤ a ∧ e.u+j < d ∧ e.y < a ∧ e.v = 0) := by
  induction x generalizing t with
  | zero => rw [quot]; exact Submodule.zero_mem _
  | succ x ih =>
    rw [quot]
    split
    · exact Submodule.add_mem _ (mon_mem _ (by simp;omega)) (ih (by omega))
    exact Submodule.zero_mem _

def normal (a y n : ℕ) : Powers := ⟨y,n-a,0,min n a⟩

theorem quot_eq (x y t : ℕ) (ht : t ≤ a) :
    xi a d * quot a d y x t + mono (normal a y (x+t)) = mono ⟨y,x,0,t⟩ := by
  induction x generalizing t with
  | zero => simp [quot,normal,Nat.sub_eq_zero_of_le ht,min_eq_left ht]
  | succ x ih =>
    by_cases h : t < a
    · rw [quot,if_pos h,mul_add,add_assoc,show x+1+t = x+(t+1) by omega,ih _ h]
      funext i p q r
      simp only [Pi.add_apply,Pi.mul_apply,xi,mono,pow_succ]
      ring_nf
      simp [CharTwo.two_eq_zero]
    · have e : t = a := by omega
      subst t
      simp [quot,normal]

def rest (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun J i p q r := ∑ n : A a,
    (∑ b : A a, Common.Ordered.recover (s (d:=d)) n.val b * J i b q b) *
      (s p ^ (n.val-a) * s r ^ min n.val a)
  map_add' := by intros; funext i p q r; simp [mul_add,sum_add_distrib,add_mul]
  map_smul' := by intros; funext i p q r; simp [mul_left_comm,← mul_sum,mul_assoc]

theorem rest_mono (y x t : ℕ) (h : x+t < 2*a) :
    rest a d (mono ⟨y,x,0,t⟩) = mono (normal a y (x+t)) := by
  funext i p q r
  have b (n : A a) :
      ∑ z : A a, Common.Ordered.recover (s (d:=d)) n.val z * mono ⟨y,x,0,t⟩ i z q z =
        u i ^ y * (if n.val = x+t then 1 else 0) := by
    rw [← recover_power s_injective n.val h,mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [mono,pow_add];ring
  simp only [rest,LinearMap.coe_mk,AddHom.coe_mk,b]
  rw [sum_eq_single_of_mem (⟨x+t,h⟩ : A a) (mem_univ _)]
  · simp [mono,normal,mul_assoc]
  intro n _ ne
  simp [show n.val ≠ x+t from fun e => ne (Fin.ext e)]

end
end Harborth.EvenGrid.Special
end

/-! ### P -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path

def P (a d j : ℕ) : Small a d j →ₗ[K a d] Slot a d :=
  ∑ i : Box a d j, (LinearMap.proj i).smulRight
    (if i.2.2.val ≤ a then quot a d i.2.1.val i.1.val i.2.2.val else 0)

def pbox (a d j : ℕ) (e : Powers) :=
  e.s+j+2 ≤ a ∧ e.u+j < d ∧ e.y < a ∧ e.v = 0

theorem p_mem (v : Small a d j) : P a d j v ∈ spanOf (pbox a d j) := by
  rw [P,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [LinearMap.smulRight_apply]
  apply Submodule.smul_mem
  split
  · exact quot_box i.1.isLt i.2.1.isLt
  exact Submodule.zero_mem _

theorem p_eq (v : Small a d j) :
    xi a d * P a d j v + rest a d (lead v) = lead v := by
  unfold lead
  rw [P,LinearMap.sum_apply,mul_sum,map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smulRight_apply,LinearMap.proj_apply]
  by_cases h : i.2.2.val ≤ a
  · rw [if_pos h,if_pos h,mul_smul_comm,map_smul,← smul_add,rest_mono _ _ _ (by omega),quot_eq _ _ _ h]
  simp [h]

theorem divided {D : B1 a d} {v : Small a d j} (hv : v ∈ EvenGrid.Special.limA D j) :
    xi a d * P a d j v = lead v := by
  obtain ⟨f,hf,h⟩ := EvenGrid.Special.representative D hv
  have z (i : A d) (p : A a) (q : A d) : lead v i p q p = 0 :=
    (EvenGrid.Special.lead_eval h p p i q).eq_zero (vanish hf.1 p i)
  have e : rest a d (lead v) = 0 := by
    funext i p q r
    simp [rest,z]
  simpa only [e,add_zero] using p_eq v

end
end Harborth.EvenGrid.Special
end

/-! ### Fold -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path Harborth.EvenGrid.Grid
def row (h : ℕ) (J : Slot a d) : Slot a d := fun q p _ r =>
  ∑ t, weight u t * u t ^ h * (wz a d * J) q p t r

def col (h : ℕ) (J : Slot a d) : Slot a d := fun q p t _ =>
  ∑ r, weight s r * s r ^ h * (wz a d * J) q p t r

theorem row_test (D : B1 a d) (J : Slot a d) (e : Powers) :
    horizontal D (fun r q p => ∑ t, weight u t * (wz a d * rev J * mono (a:=a) (d:=d) e : Slot a d) t r q p) =
      EvenGrid.Special.atA D (row e.u J) e.y e.v e.s := by
  simp only [horizontal,EvenGrid.Special.atA,row,EvenGrid.Special.base,mul_sum,Pi.mul_apply,wz,rev,mono]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro t _
  by_cases g : p = r
  · subst r; simp [CharTwo.add_self_eq_zero]
  rw [D.separate (.inr (.inl r)) (.inl (p,q)) (by simp [Common.ends,g])]
  ring

theorem col_test (D : B1 a d) (J : Slot a d) (e : Powers) :
    vertical D (fun t q p => ∑ r, weight s r * (wz a d * rev J * mono (a:=a) (d:=d) e : Slot a d) t r q p) =
      EvenGrid.Special.atB D (col e.s J) e.y e.v e.u := by
  simp only [vertical,EvenGrid.Special.atB,col,EvenGrid.Special.base,mul_sum,Pi.mul_apply,wz,rev,mono]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro r _
  by_cases g : q = t
  · subst t; simp [CharTwo.add_self_eq_zero]
  rw [D.separate (.inr (.inr t)) (.inl (p,q)) (by simp [Common.ends,g])]
  ring

theorem fold (D : B1 a d) (J : Slot a d) (e : Powers) :
    form D J (mono e) =
      EvenGrid.Special.atA D (row e.u J) e.y e.v e.s + EvenGrid.Special.atB D (col e.s J) e.y e.v e.u := by
  rw [via_form]
  change viaSum D (wz a d * rev J * mono e) = _
  rw [via_free,row_test,col_test]

end
end Harborth.EvenGrid.Special
end

/-! ### Projections -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path Harborth.EvenGrid.Grid
def powT (a d : ℕ) : Slot a d := fun _ _ t _ => u t ^ (d-1)
def X (a d j : ℕ) : Small a d j →ₗ[K a d] Slot a d :=
  (LinearMap.mul _ _ (powT a d)).comp (P a d j)

def yp (i : Box a d j) : Powers :=
  ⟨i.2.1.val,i.1.val,a+d-1-i.2.2.val,a-1⟩
def Y (a d j : ℕ) : Small a d j →ₗ[K a d] Slot a d :=
  ∑ i : Box a d j, (LinearMap.proj i).smulRight
    (if a < i.2.2.val then mono (yp i) else 0)

theorem X_box (v : Small a d j) (hd : 0 < d) : X a d j v ∈ ASpace a d := by
  have h := p_mem v
  change powT a d * P a d j v ∈ _
  generalize P a d j v = f at *
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold pbox at he
    have eq : powT a d * mono e = mono ⟨e.u,e.s,d-1,e.y⟩ := by
      funext i p q r
      simp only [powT,Pi.mul_apply,mono,he.2.2.2,pow_zero]; ring
    rw [eq]; apply mon_mem; simp only [fringeA]; omega
  | zero => simp
  | add _ _ _ _ x y => rw [mul_add]; exact Submodule.add_mem _ x y
  | smul c _ _ t => rw [mul_smul_comm]; exact Submodule.smul_mem _ c t

theorem Y_box (v : Small a d j) : Y a d j v ∈ GSpace a d := by
  rw [Y,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [LinearMap.smulRight_apply]
  apply Submodule.smul_mem
  split
  · refine ⟨mono (high (yp i)),mon_mem _ ?_,?_⟩
    · have := i.1.isLt; simp only [fringeB,high,yp]; omega
    rw [hi_mono]; rfl
  exact Submodule.zero_mem _

end
end Harborth.EvenGrid.Special
end

/-! ### Read -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path Harborth.EvenGrid.Grid
def lp (i : Box a d j) : Powers := ⟨i.2.1.val,i.1.val,0,i.2.2.val⟩

theorem read_lead (v : Small a d j) (i : Box a d j) (hi : i.2.2.val ≤ a) :
    decode a d (lp i) (lead v) = v i := by
  classical
  have h := i.1.isLt
  have g := i.2.1.isLt
  change decode a d (lp i) (∑ k : Box a d j, if k.2.2.val ≤ a then v k • mono (lp k) else 0) = _
  rw [map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [if_pos hi,map_smul,decode_full _ _ (by simp only [lp]; omega),
      if_pos (show lp i = _ from rfl),smul_eq_mul,mul_one]
  intro k _ ne
  split
  · have e : lp i ≠ lp k := by
      intro eq
      simp only [lp,Powers.mk.injEq,Fin.val_inj] at eq
      exact ne (Prod.ext eq.2.1 (Prod.ext eq.1 eq.2.2.2)).symm
    rw [map_smul,decode_full _ _ (by simp only [lp];omega),if_neg e,smul_zero]
  rw [map_zero]

theorem read_Y (v : Small a d j) (i : Box a d j) (hi : a < i.2.2.val) :
    decode a d (yp i) (Y a d j v) = v i := by
  classical
  have := i.1.isLt
  rw [Y,LinearMap.sum_apply,map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [LinearMap.smulRight_apply,LinearMap.proj_apply,if_pos hi,map_smul,
      decode_full _ _ (by simp only [yp]; omega),if_pos rfl,smul_eq_mul,mul_one]
  intro k _ ne
  rw [LinearMap.smulRight_apply]
  split
  · have e : yp i ≠ yp k := by
      intro eq
      simp only [yp,Powers.mk.injEq,Fin.val_inj] at eq
      exact ne (Prod.ext eq.2.1 (Prod.ext eq.1 (Fin.ext (by omega)))).symm
    rw [map_smul,decode_full _ _ (by simp only [yp];omega),if_neg e,smul_zero]
  simp

theorem read_pair {D : B1 a d} {v : Small a d j} (h : v ∈ EvenGrid.Special.limA D j)
    (hx : X a d j v = 0) (hy : Y a d j v = 0) : v = 0 := by
  have z : P a d j v = 0 := by
    funext i p q r
    have e : u q ^ (d-1) * P a d j v i p q r = 0 := congrFun (congrFun (congrFun (congrFun hx i) p) q) r
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (u_ne q))
  have g := divided h
  rw [z,mul_zero] at g
  funext i
  rcases le_or_gt i.2.2.val a with l|l
  · rw [← read_lead v i l,← g,map_zero];rfl
  rw [← read_Y v i l,hy,map_zero];rfl

end
end Harborth.EvenGrid.Special
end

/-! ### Peak -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {n h l : ℕ} {k : Type} [Field k] [CharP k 2]

theorem peak {x : A n → k} (hx : Function.Injective x)
    (hh : h < n) (hl : l < n) (c b : k) :
    ∑ p, weight x p * x p ^ h * ((b+x p) * (x p ^ l * c)) =
      if h+1=n ∧ l+1=n then c else 0 := by
  have t : (∑ p, weight x p * x p ^ h * ((b+x p) * (x p ^ l * c))) =
      b*c*(∑ p, weight x p * x p ^ (h+l)) + c*(∑ p, weight x p * x p ^ (h+l+1)) := by
    simp only [mul_sum,← sum_add_distrib,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => by ring
  rw [t,Common.Ordered.free hx (by omega),power hx _ (by rw [Fintype.card_fin];omega),Fintype.card_fin]
  split_ifs <;> first | omega | simp

theorem top {x : A n → k} (hx : Function.Injective x)
    (hh : h < n) (hl : l ≤ n) (c : k) :
    ∑ p, weight x p * x p ^ h * (x p ^ l * c) =
      if h+1=n ∧ l=n then c else 0 := by
  have t : (∑ p, weight x p * x p ^ h * (x p ^ l * c)) =
      c*(∑ p, weight x p * x p ^ (h+l)) := by
    simp only [mul_sum,pow_add]
    exact sum_congr rfl fun _ _ => by ring
  rw [t,power hx _ (by rw [Fintype.card_fin];omega),Fintype.card_fin]
  split_ifs <;> first | omega | simp

end
end Harborth.EvenGrid.Special
end

/-! ### Row -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {D : B1 a d} {v : Small a d j} {h : ℕ}

theorem wz_X (hv : v ∈ EvenGrid.Special.limA D j) (q : A d) (p : A a) (t : A d) (r : A a) :
    (wz a d * X a d j v) q p t r =
      (u q+u t)*(u t^(d-1)*lead v q p q r) := by
  have e : lead v q p q r = lead v q p t r := by
    simp only [lead,Finset.sum_apply]
    apply sum_congr rfl; intro i _
    split <;> simp [mono]
  rw [e,← divided hv]
  change (s p+s r)*(u q+u t)*(u t^(d-1)*P a d j v q p t r) = _
  simp only [Pi.mul_apply,xi]
  ring

theorem row_X (hv : v ∈ EvenGrid.Special.limA D j) (hh : h < d) :
    row h (X a d j v) = if h+1=d then lead v else 0 := by
  funext q p t r
  unfold row
  simp_rw [wz_X hv]
  rw [peak u_injective hh (by omega)]
  have e : lead v q p q r = lead v q p t r := by
    simp only [lead,Finset.sum_apply]
    apply sum_congr rfl; intro i _
    split <;> simp [mono]
  rw [e,show d-1+1=d by omega]
  split <;> simp_all

theorem row_Y (v : Small a d j) (hh : h < d) : row h (Y a d j v) = 0 := by
  funext q p t r
  simp only [row,Y,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Pi.mul_apply,Finset.sum_apply,mul_sum,Pi.zero_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  split_ifs with hi
  · have g := peak (u_injective (a:=a) (d:=d)) hh
      (show a+d-1-i.2.2.val < d by omega)
      ((s p+s r)*v i*u q^i.2.1.val*s p^i.1.val*s r^(a-1)) (u q)
    rw [if_neg (by omega)] at g
    refine Eq.trans ?_ g
    apply sum_congr rfl
    intro z _
    simp only [wz,Pi.smul_apply,smul_eq_mul,mono,yp]
    ring
  simp

end
end Harborth.EvenGrid.Special
end

/-! ### Col -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {D : B1 a d} {v : Small a d j} {h : ℕ}

def term (v : Small a d j) (q : A d) (p : A a) (t : A d) (i : Box a d j) :=
  (u q+u t)*v i *u q^i.2.1.val*s p^i.1.val*u t^(a+d-1-i.2.2.val)

theorem col_X (hv : v ∈ EvenGrid.Special.limA D j) (hh : h < a) (q : A d) (p : A a) (t : A d) (r : A a) :
    col h (X a d j v) q p t r =
      ∑ i : Box a d j, if h+1=a ∧ i.2.2.val=a then term v q p t i else 0 := by
  unfold col
  simp_rw [wz_X hv]
  simp only [lead,Finset.sum_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.2.2.val ≤ a
  · simp only [if_pos hi,Pi.smul_apply,smul_eq_mul,mono,pow_zero]
    have w := EvenGrid.Special.top (s_injective (a:=a) (d:=d)) hh hi
      ((u q+u t)*v i*u q^i.2.1.val*s p^i.1.val*u t^(d-1))
    refine Eq.trans ?_ (w.trans ?_)
    · exact sum_congr rfl fun _ _ => by ring
    split
    · unfold term; rw [show a+d-1-i.2.2.val = d-1 by omega]
    rfl
  simp [hi,show i.2.2.val ≠ a by omega]

theorem col_Y (v : Small a d j) (ha : 0 < a) (q : A d) (p : A a) (t : A d) (r : A a) :
    col (a-1) (Y a d j v) q p t r =
      ∑ i : Box a d j, if a < i.2.2.val then term v q p t i else 0 := by
  simp only [col,Y,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Pi.mul_apply,Finset.sum_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  split_ifs with hi
  · have g := peak (s_injective (a:=a) (d:=d)) (h:=a-1) (l:=a-1)
      (by omega) (by omega) (term v q p t i) (s p)
    rw [if_pos (by omega)] at g
    refine Eq.trans ?_ g
    apply sum_congr rfl
    intro z _
    simp only [wz,Pi.smul_apply,smul_eq_mul,mono,yp,term]
    ring
  simp

end
end Harborth.EvenGrid.Special
end

/-! ### Both -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable {D : B1 a d} {v : Small a d j} {h : ℕ}

theorem col_below (hv : v ∈ EvenGrid.Special.limA D j) (hh : h+1 < a) :
    col h (X a d j v) = 0 := by
  funext q p t r
  rw [col_X hv (by omega)]
  simp [hh.ne]

theorem col_both (hv : v ∈ EvenGrid.Special.limA D j) (ha : 0 < a) :
    col (a-1) (X a d j v + Y a d j v) = eta a d * wide v := by
  have add : ∀ J L : Slot a d, col (a-1) (J+L) = col (a-1) J + col (a-1) L := by
    intro J L; funext q p t r; simp only [col,mul_add,Pi.add_apply,sum_add_distrib]
  rw [add]
  funext q p t r
  simp only [Pi.add_apply]
  rw [col_X hv (by omega),col_Y v ha,← sum_add_distrib]
  simp only [Pi.mul_apply,eta,wide,Finset.sum_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i.2.2.val a with hi|hi|hi
  · simp [hi.ne,not_le.mpr hi,not_lt.mpr hi.le]
  · simp [hi,show a-1+1=a by omega,term,mono];ring
  simp [hi,hi.le,hi.ne',term,mono];ring

theorem row_both (hv : v ∈ EvenGrid.Special.limA D j) (hh : h < d) :
    row h (X a d j v + Y a d j v) = if h+1=d then lead v else 0 := by
  have add : ∀ J L : Slot a d, row h (J+L) = row h J + row h L := by
    intro J L; funext q p t r; simp only [row,mul_add,Pi.add_apply,sum_add_distrib]
  rw [add,row_Y v hh,add_zero,row_X hv hh]

end
end Harborth.EvenGrid.Special
end

/-! ### Tests -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path Harborth.EvenGrid.Grid
variable {D : B1 a d} {v : Small a d j}

theorem low_box (hv : v ∈ EvenGrid.Special.limA D j) (hd : 0 < d)
    (L : Slot a d) (g : L ∈ coreSpace a d ⊔ ASpace a d) :
    form D (X a d j v) L = 0 := by
  have l : coreSpace a d ⊔ ASpace a d ≤ spanOf (fun e => core a d e ∨ fringeA a d e) :=
    sup_le (lift_span fun _ => Or.inl) (lift_span fun _ => Or.inr)
  apply LinearMap.mem_ker.mp
  suffices w : spanOf (fun e => core a d e ∨ fringeA a d e) ≤ ker (form D (X a d j v)) from w (l g)
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply LinearMap.mem_ker.mpr
  unfold core fringeA at he
  rw [fold,row_X hv (by omega),col_below hv (by omega)]
  have z : EvenGrid.Special.atB D 0 e.y e.v e.u = 0 := by simp [EvenGrid.Special.atB]
  rw [z,add_zero]
  split
  · obtain ⟨f,hf,k⟩ := EvenGrid.Special.representative D hv
    exact EvenGrid.Special.low_test hf k hd (by omega) (by omega) (by omega)
  simp [EvenGrid.Special.atA]

theorem high_box (hv : v ∈ EvenGrid.Special.limA D j) (ha : 0 < a)
    (L : Slot a d) (g : L ∈ BSpace a d) :
    form D (X a d j v + Y a d j v) L = 0 := by
  apply LinearMap.mem_ker.mp
  suffices w : BSpace a d ≤ ker (form D (X a d j v + Y a d j v)) from w g
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply LinearMap.mem_ker.mpr
  unfold fringeB at he
  rw [fold,show e.s = a-1 by omega,row_both hv (by omega),col_both hv ha]
  obtain ⟨f,hf,k⟩ := EvenGrid.Special.representative D hv
  have t := EvenGrid.Special.high_test hf k ha (show e.y < a+j by omega)
    (show e.v+1 < d+j by omega) (show e.u < d by omega)
  by_cases h : e.u+1=d
  · simpa only [h,if_true] using t
  simpa [h,EvenGrid.Special.atA] using t

end
end Harborth.EvenGrid.Special
end
