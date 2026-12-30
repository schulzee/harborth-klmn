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
import Harborth.Count.Common.Leading
import Harborth.Count.Even.Restrict
import Harborth.Count.Even.Paths
import Harborth.Count.Even.Quotient
import Harborth.Count.Odd.Division
import Harborth.OneGrid.EvenLifts.Product

/-!
# The count for an even grid: Samples
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Samples, Xi, Link, Lift, Cross, Interp, Bridge, Face, Back, Read, Equal, Diff, Join, Final.
Main results: `table_gap` (the reduction of a table to one even grid) and `cut_inputs`.
-/

/-! ### Samples -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Polynomial Harborth.Lists.Positive.Filtration
open Harborth.Chains.Pencil (starC)
open scoped Classical
noncomputable section
variable {a d n : ℕ} (B : EvenGrid.Table a d n) (y : Fin n → K a d)
abbrev Places (a d n : ℕ) := Fin n × A a × A d × T a d

def marks := univ.filter fun z : Places a d n =>
  z.2.2.2 ≠ .inl z.2.1 ∧ z.2.2.2 ≠ .inr z.2.2.1 ∧
    B.bit (.inl (z.2.1,z.2.2.1)) (starC z.1 z.2.2.2) = 1

theorem sep (p : A a) (q : A d) (c : Fin n) (r : T a d) :
    Independent (.inl (p,q)) (starC c r) ↔ r ≠ .inl p ∧ r ≠ .inr q := by
  cases r <;> simp [Independent,starC,ends,ne_comm]

theorem marks_card : ((marks B).card:ℤ) = mix B (index a d) := by
  simp only [marks,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Fintype.sum_prod_type,mix,hit,edge,sep,and_assoc]
  conv_rhs =>
    enter [2,p,2,q]
    rw [sum_comm]
  conv_rhs =>
    enter [2,p]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← (index a d).sum_comp]

abbrev Polys (a d : ℕ) := Box a d 0 → (K a d)[X]
def samples : Polys a d →ₗ[K a d] (↥(marks B) → K a d) where
  toFun f z := value (ev (y z.val.1) f) z.val.2.1 z.val.2.2.1 (lam z.val.2.2.2)
  map_add' f g := by
    funext z
    simp only [map_add,value,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c f := by
    funext z
    simp only [map_smul,value,Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply,← mul_assoc]

theorem ker_samples (f : Polys a d) :
    f ∈ LinearMap.ker (samples B y) ↔ ∀ c, ev (y c) f ∈ supported (grid c B) 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro h c p q r hp hq he
    exact h ⟨(c,p,q,r),mem_filter.mpr ⟨mem_univ _,hp,hq,he⟩⟩
  · rintro h ⟨⟨c,p,q,r⟩,hz⟩
    obtain ⟨hp,hq,he⟩ := (mem_filter.mp hz).2
    exact h c p q r hp hq he

def scale (z : Places a d n) :=
  weight y z.1 * weight (s (d:=d)) z.2.1 * weight (u (a:=a)) z.2.2.1 * weight lam z.2.2.2

theorem scale_ne (hy : Function.Injective y) (z : Places a d n) : scale y z ≠ 0 := by
  have hx : Function.Injective (s (a:=a) (d:=d)) :=
    node_injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  have hu : Function.Injective (u (a:=a) (d:=d)) :=
    node_injective.comp (Sum.inl_injective.comp Sum.inr_injective)
  have hl : Function.Injective (lam (a:=a) (d:=d)) := node_injective.comp Sum.inr_injective
  simp [scale,Ordered.weight_nonzero hy,Ordered.weight_nonzero hx,Ordered.weight_nonzero hu,
    Ordered.weight_nonzero hl]

end
end Harborth.EvenGrid
namespace Harborth.EvenGrid
open Common Common.Cube Finset Polynomial Harborth.Lists.Positive.Filtration Module
open Harborth.Chains.Pencil (starC)
open scoped Classical
noncomputable section
variable {a d n t : ℕ} (B : EvenGrid.Table a d n) (y : Fin n → K a d)

def sample (f : Polys a d) (z : Places a d n) :=
  value (ev (y z.1) f) z.2.1 z.2.2.1 (lam z.2.2.2)

theorem sample_ortho (hy : Function.Injective y) (b : Fin n)
    (f : Polys a d) (hf : f ∈ PoolA y t) (g : Polys a d) (hg : g ∈ PoolB y (n-t)) :
    ∑ z : ↥(marks B), scale y z.val * samples B y f z * samples B y g z = 0 := by
  have h := form_zero B b hy (mem_space.mp hf).1 (mem_space.mp hg).1
  let v (z : Places a d n) := scale y z * sample y f z * sample y g z
  suffices H : ∑ z ∈ marks B, v z = 0 by
    rw [← sum_attach] at H
    exact H
  rw [marks,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Eq.trans ?_ h
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => ?_
  simp only [v,scale,sample,term,grid,embed,Sum.elim_inl,Sum.elim_inr]
  by_cases e : r = .inl p
  · subst r
    simp [vanA ((mem_space.mp hf).2 c) p q]
  by_cases w : r = .inr q
  · subst r
    simp [vanB ((mem_space.mp hg).2 c) p q]
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with k|k
  · simp [k]
  simp only [e,w,k,ne_eq,not_false_eq_true,true_and,if_true,map_one]
  ring

theorem kernels (t : ℕ) :
    PoolA y t ⊓ LinearMap.ker (samples B y) = space y (localA B 0) t ∧
    PoolB y t ⊓ LinearMap.ker (samples B y) = space y (localB B 0) t := by
  constructor <;> apply Submodule.ext <;> intro f <;>
    simp only [PoolA,PoolB,Submodule.mem_inf,mem_space,ker_samples,localA,localB,forall_and] <;>
    tauto

theorem mixed_count (hy : Function.Injective y) (b : Fin n) (ht : t ≤ n) :
    tau a d n ≤ mix B (index a d) + (dimA B y 0 t + dimB B y 0 (n-t)) := by
  have h := bound_pair (fun z : ↥(marks B) => scale y z.val)
    (PoolA y t) (PoolB y (n-t)) (fun i => scale_ne y hy i.val)
    (samples B y) (sample_ortho B y hy b)
  rw [Fintype.card_coe,(kernels B y t).1,(kernels B y (n-t)).2] at h
  have eq := marks_card B
  unfold dimA dimB D
  have lo := pool_dim hy ht
  omega

end
end Harborth.EvenGrid
end

/-! ### Xi -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Polynomial Harborth.Lists.Positive.Filtration
open Harborth.Chains.Pencil (starC)
noncomputable section
variable {a d n j t : ℕ} (B : EvenGrid.Table a d n) (b : Fin n) {y : Fin n → K a d}

def xi (y : Fin n → K a d) (z : T a d) (e h : ℕ) (v : Fin n → T a d → K a d) :=
  ∑ c, ∑ r, weight y c * y c ^ e * weight lam r * lam r ^ h *
    entry B (starC b z) (starC c r) * v c r

def corner (y : Fin n → K a d) (f : Box a d j → (K a d)[X]) (p : A a) (q : A d)
    (c : Fin n) (r : T a d) := value (ev (y c) f) p q (lam r)

theorem outer_zero (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (p : A a) (q : A d) (r : T a d) {e : ℕ} (he : e < n-t) :
    ∑ c, weight y c * y c ^ e * corner y f p q c r = 0 := by
  simp only [corner,value,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have h := zero_product hy (mem_box.mp hf i)
    (show (X^e : (K a d)[X]).degree < ↑(n-t) by rw [degree_X_pow]; exact_mod_cast he)
  simp only [eval_pow,eval_X] at h
  rw [← zero_mul (s p ^ i.1.val * u q ^ i.2.1.val * lam r ^ i.2.2.val),← h,sum_mul]
  apply sum_congr rfl
  intro c _
  rw [ev_apply]
  ring

theorem label_zero (f : Coef a d j) (p : A a) (q : A d) {h : ℕ} (hh : h < a+d) :
    ∑ r, weight lam r * lam r ^ h * value f p q (lam r) = 0 := by
  simp only [value,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have e := low_power (lz (a:=a) (d:=d)) (m:=h+i.2.2.val)
    (by simp only [T,A,Fintype.card_sum,Fintype.card_fin]; omega)
  rw [← zero_mul (f i * s p ^ i.1.val * u q ^ i.2.1.val),← e,sum_mul]
  apply sum_congr rfl
  intro r _
  rw [pow_add]
  ring

theorem vanish_split {I J k : Type} [Fintype I] [Fintype J] [Field k] (L : I → J → k)
    (u : I → k) (v : J → k) (e : I → J → k)
    (he : ∀ i j, e i j = u i + v j)
    (hl : ∀ i, ∑ j, L i j = 0) (hr : ∀ j, ∑ i, L i j = 0) :
    ∑ i, ∑ j, L i j * e i j = 0 := by
  simp_rw [he,mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun i j => L i j * v j)]
  simp only [← sum_mul,hl,hr,zero_mul,sum_const_zero,add_zero]

theorem triangle_zero (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (p : A a) (q : A d) {e h : ℕ} (he : e < n-t) (hh : h < a+d) :
    xi B b y (.inl p) e h (corner y f p q) + xi B b y (.inr q) e h (corner y f p q) =
      ∑ c, ∑ r, weight y c * y c ^ e * weight lam r * lam r ^ h *
        entry B (.inl (p,q)) (starC c r) * corner y f p q c r := by
  let z : T a d := .inl p
  let M (c : Fin n) (r : T a d) := entry B (.inl (p,q)) (starC c r) +
    entry B (starC b (.inl p)) (starC c r) + entry B (starC b (.inr q)) (starC c r)
  have split (c : Fin n) (r : T a d) : M c r = M c z + M b z + M b r := by
    have k := mask_change B b c p q r z
    unfold changeStar changeBit at k
    unfold M
    rw [← sub_eq_zero,CharTwo.sub_eq_add]
    exact Eq.trans (by ac_rfl) (CharTwo.add_eq_zero.mpr k)
  let L (c : Fin n) (r : T a d) :=
    weight y c * y c ^ e * weight lam r * lam r ^ h * corner y f p q c r
  have hl (c : Fin n) : ∑ r, L c r = 0 := by
    rw [← zero_mul (weight y c * y c ^ e),
      ← label_zero (ev (y c) f) p q hh,sum_mul]
    apply sum_congr rfl
    intro r _
    unfold L corner
    ring
  have hr (r : T a d) : ∑ c, L c r = 0 := by
    rw [← zero_mul (weight lam r * lam r ^ h),← outer_zero hy hf p q r he,sum_mul]
    apply sum_congr rfl
    intro c _
    unfold L
    ring
  apply CharTwo.add_eq_zero.mp
  refine Eq.trans ?_ (vanish_split L (fun c => M c z + M b z) (M b) M split hl hr)
  simp only [xi,← sum_add_distrib]
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  unfold L M
  ring

end
end Harborth.EvenGrid
end

/-! ### Link -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Polynomial Harborth.Lists.Positive.Filtration
open Harborth.Chains.Pencil (starC)
noncomputable section
variable {a d n j t : ℕ} (B : EvenGrid.Table a d n) (b : Fin n) {y : Fin n → K a d}
def gap (y : Fin n → K a d) (f : Box a d j → (K a d)[X])
    (p : A a) (q : A d) (e h : ℕ) :=
  xi B b y (.inl p) e h (corner y f p q) + xi B b y (.inr q) e h (corner y f p q)

theorem gap_eq (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (p : A a) (q : A d) (z : T a d)
    (van : ∀ c r, r ≠ z → B.bit (.inl (p,q)) (starC c r) = 1 → corner y f p q c r = 0)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d) :
    gap B b y f p q e h = lam z ^ h * gap B b y f p q e 0 := by
  unfold gap
  rw [triangle_zero B b hy hf p q he hh,triangle_zero B b hy hf p q he (show 0 < a+d by omega)]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  by_cases ez : r = z
  · subst r
    ring
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with h|h
  · simp [entry,h]
  simp [van c r ez h]

theorem gapA (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ space y (localA B j) t) (p : A a) (q : A d)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d) :
    gap B b y f p q e h = lam (.inr q) ^ h * gap B b y f p q e 0 := by
  refine gap_eq B b hy (mem_space.mp hf).1 p q _ ?_ he hh
  intro c r hn hr
  obtain ⟨hs,hz⟩ := (mem_space.mp hf).2 c
  by_cases g : r = .inl p
  · subst r; exact vanA hz p q
  exact hs p q r g hn hr

theorem gapB (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ space y (localB B j) t) (p : A a) (q : A d)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d) :
    gap B b y f p q e h = lam (.inl p) ^ h * gap B b y f p q e 0 := by
  refine gap_eq B b hy (mem_space.mp hf).1 p q _ ?_ he hh
  intro c r hn hr
  obtain ⟨hs,hz⟩ := (mem_space.mp hf).2 c
  by_cases g : r = .inr q
  · subst r; exact vanB hz p q
  exact hs p q r hn g hr

end
end Harborth.EvenGrid
end

/-! ### Lift -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d j n t v : ℕ}
abbrev PolyBox (a d j : ℕ) := Box a d j → (K a d)[X]

theorem force (nodes : A v → T a d) (hn : Function.Injective nodes) (hk : 2 ≤ a+d)
    (W : ℕ → A v → K a d)
    (h₁ : ∀ h < a+d, ∀ i, W h i = lam (nodes i)^h * W 0 i)
    (h₂ : ∀ h < a+d, ∀ e < v, ∑ i, weight (fun r => node (.inl (nodes r))) i *
       node (.inl (nodes i))^e * W h i = 0) :
    ∀ h < a+d, ∀ i, W h i = 0 := by
  let x (i) := node (.inl (nodes i))
  have hx : Function.Injective x := node_injective.comp (Sum.inl_injective.comp hn)
  have h := distinguish hk nodes hn (fun i => weight x i * W 0 i) (by
    intro e h
    rw [← h₂ h.val h.isLt e.val e.isLt]
    refine sum_congr rfl fun i _ => ?_
    rw [h₁ h.val h.isLt]
    unfold x
    ring)
  intro b hb i
  have z := (mul_eq_zero.mp (show weight x i * W 0 i = 0 from congrFun h i)).resolve_left
    (Ordered.weight_nonzero hx i)
  rw [h₁ b hb,z,mul_zero]

theorem row_low (f : Coef a d j) (p : A a) (r : T a d) {l : ℕ} (hl : l < d+j) :
    ∑ q, weight u q * u q ^ l * value f p q (lam r) = 0 := by
  simp only [value,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have z := low_power (uy (a:=a) (d:=d)) (m:=l+i.2.1.val) (by simp [A];omega)
  rw [← zero_mul (f i*s p^i.1.val*lam r^i.2.2.val),← z,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_add]
  ring

theorem col_low (f : Coef a d j) (q : A d) (r : T a d) {l : ℕ} (hl : l < a+j) :
    ∑ p, weight s p * s p ^ l * value f p q (lam r) = 0 := by
  simp only [value,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have z := low_power (sx (a:=a) (d:=d)) (m:=l+i.1.val) (by simp [A];omega)
  rw [← zero_mul (f i*u q^i.2.1.val*lam r^i.2.2.val),← z,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [pow_add]
  ring

variable (B : EvenGrid.Table a d n) (b : Fin n) (y : Fin n → K a d)
theorem xi_sum {I : Type} [Fintype I] (w : I → K a d)
    (z : T a d) (e h : ℕ) (V : I → Fin n → T a d → K a d) :
    ∑ i, w i * xi B b y z e h (V i) =
      xi B b y z e h (fun c r => ∑ i, w i * V i c r) := by
  simp only [xi,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem xi_row (f : PolyBox a d j) (p : A a) (z : T a d) (e h : ℕ)
    {l : ℕ} (hl : l < d+j) :
    ∑ q, weight u q * u q ^ l * xi B b y z e h (corner y f p q) = 0 := by
  rw [xi_sum B b y (fun q => weight u q * u q ^ l) z e h (corner y f p)]
  simp only [xi,corner,row_low _ _ _ hl,mul_zero,sum_const_zero]

theorem xi_col (f : PolyBox a d j) (q : A d) (z : T a d) (e h : ℕ)
    {l : ℕ} (hl : l < a+j) :
    ∑ p, weight s p * s p ^ l * xi B b y z e h (corner y f p q) = 0 := by
  rw [xi_sum B b y (fun p => weight s p * s p ^ l) z e h (fun p => corner y f p q)]
  simp only [xi,corner,col_low _ _ _ hl,mul_zero,sum_const_zero]

end
end Harborth.EvenGrid
end

/-! ### Cross -/
section
namespace Harborth.EvenGrid
open Common Common.Cube Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d j n t v : ℕ}

theorem cross {I : Type} [Fintype I] (nodes : A v → T a d) (hn : Function.Injective nodes)
    (hk : 2 ≤ a+d) (w : I → K a d) (M N : ℕ → I → A v → K a d)
    (h : ∀ e < a+d, ∀ p q, M e p q + N e p q =
      lam (nodes q)^e * (M 0 p q + N 0 p q))
    (hm : ∀ e < a+d, ∀ p, ∀ i < v, ∑ q, weight (fun r => node (.inl (nodes r))) q *
      node (.inl (nodes q))^i * M e p q = 0)
    (hn' : ∀ e < a+d, ∀ q, ∑ p, w p * N e p q = 0) :
    ∀ e < a+d, ∀ q, ∑ p, w p * M e p q = 0 := by
  apply force nodes hn hk (fun e q => ∑ p, w p * M e p q)
  · intro e he q
    have h' := congrArg (fun f : I → K a d => ∑ p, w p * f p)
      (funext fun p => h e he p q)
    simp only [mul_add,sum_add_distrib,mul_left_comm (w _) (lam _ ^ e),hn' e he,
      hn' 0 (by omega),add_zero,mul_zero,← mul_sum] at h'
    exact h'
  · intro e he i hi
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun p _ => ?_
    rw [← mul_zero (w p),← hm e he p i hi,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (B : EvenGrid.Table a d n) (b : Fin n) {y : Fin n → K a d}
theorem liftA (hk : 2 ≤ a+d) (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t)
    (q : A d) {e h i : ℕ} (he : e < n-t) (hh : h < a+d) (hi : i < a+j) :
    ∑ p, weight s p * s p ^ i * xi B b y (.inl p) e h (corner y f p q) = 0 := by
  exact cross Sum.inr Sum.inr_injective hk (fun p => weight s p * s p ^ i)
    (fun m p q => xi B b y (.inl p) e m (corner y f p q))
    (fun m p q => xi B b y (.inr q) e m (corner y f p q))
    (fun _ hm p q => gapA B b hy hf p q he hm)
    (fun _ _ p _ hi => xi_row B b y f p _ _ _ (by omega))
    (fun _ _ q => xi_col B b y f q _ _ _ hi) h hh q

theorem liftB (hk : 2 ≤ a+d) (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t)
    (p : A a) {e h i : ℕ} (he : e < n-t) (hh : h < a+d) (hi : i < d+j) :
    ∑ q, weight u q * u q ^ i * xi B b y (.inr q) e h (corner y f p q) = 0 := by
  exact cross Sum.inl Sum.inl_injective hk (fun q => weight u q * u q ^ i)
    (fun m q p => xi B b y (.inr q) e m (corner y f p q))
    (fun m q p => xi B b y (.inl p) e m (corner y f p q))
    (fun m hm q p => by
      rw [add_comm,add_comm (xi B b y (.inr q) e 0 _)]
      exact gapB B b hy hf p q he hm)
    (fun _ _ q _ hi => xi_col B b y f q _ _ _ (by omega))
    (fun _ _ p => xi_row B b y f p _ _ _ hi) h hh p

end
end Harborth.EvenGrid
end

/-! ### Interp -/
section
namespace Harborth.EvenGrid
open Common Finset Polynomial
noncomputable section
variable {a d : ℕ} {Z : Type} [Field Z] [CharP Z 2]
def fstHalf {a : ℕ} := Fin.castLE (show a ≤ 2*a by omega)
def basis (x : A a → Z) (p : Fin a) := Lagrange.basis univ (x ∘ fstHalf) p

omit [CharP Z 2] in
theorem restore (x : A a → Z) (hx : Function.Injective x) (f : Z[X]) (hf : f.degree < ↑a)
    (z : Z) : (∑ p, (basis x p).eval z * f.eval (x (fstHalf p))) = f.eval z := by
  have hi : Function.Injective (x ∘ fstHalf) := hx.comp (Fin.castLE_injective _)
  have e := Lagrange.eq_interpolate (s:=univ) hi.injOn
    (f:=f) (by rw [card_univ,Fintype.card_fin]; exact hf)
  conv_rhs => rw [e,Lagrange.interpolate_apply,eval_finsetSum]
  apply sum_congr rfl
  intro p _
  rw [eval_mul,eval_C,mul_comm]
  rfl

theorem recover_low (x : A a → Z) (hx : Function.Injective x) (v : A a → Z)
    (h : ∀ i < a, ∑ p, weight x p * x p ^ i * v p = 0) (q : A a) :
    ∑ p, (basis x p).eval (x q) * v (fstHalf p) = v q := by
  obtain ⟨f,⟨hf,hv⟩,_⟩ := (scalar_test hx v (h:=a) (by simp [A];omega)).mp
    (by simp only [A,Fintype.card_fin];exact fun i hi => h i (by omega))
  simp_rw [← hv]
  exact restore x hx f hf _

def extend (x : A a → Z) (y : A d → Z) (v : A a → A d → Z) :=
  ∑ p, ∑ q, basis x p * basis y q * C (v (fstHalf p) (fstHalf q))

omit [CharP Z 2] in
theorem extend_degree {x : A a → Z} {y : A d → Z} (hx : Function.Injective x)
    (hy : Function.Injective y) (v : A a → A d → Z) : (EvenGrid.extend x y v).degree < ↑(a+d-1) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.sum_mem
  intro q _
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_mul_le ..) ?_
  have hx' : Function.Injective (x ∘ fstHalf) := hx.comp (Fin.castLE_injective _)
  have hy' : Function.Injective (y ∘ fstHalf) := hy.comp (Fin.castLE_injective _)
  rw [degree_mul,basis,basis,Lagrange.degree_basis hx'.injOn (mem_univ _),
    Lagrange.degree_basis hy'.injOn (mem_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  refine lt_of_le_of_lt (add_le_add le_rfl degree_C_le) ?_
  rw [add_zero,← Nat.cast_add]
  norm_cast
  have hp := p.isLt
  have hq := q.isLt
  omega

theorem atX {x : A a → Z} (hx : Function.Injective x) (y : A d → Z) (v : A a → A d → Z)
    (hv : ∀ q, ∀ i < a, ∑ p, weight x p * x p ^ i * v p q = 0) (p : A a) :
    (EvenGrid.extend x y v).eval (x p) = ∑ q, (basis y q).eval (x p) * v p (fstHalf q) := by
  simp only [EvenGrid.extend,eval_finsetSum,eval_mul,eval_C]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  conv_rhs => rw [← recover_low x hx (fun r => v r (fstHalf q)) (hv _) p,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem atY (x : A a → Z) {y : A d → Z} (hy : Function.Injective y) (v : A a → A d → Z)
    (hv : ∀ p, ∀ i < d, ∑ q, weight y q * y q ^ i * v p q = 0) (q : A d) :
    (EvenGrid.extend x y v).eval (y q) = ∑ p, (basis x p).eval (y q) * v (fstHalf p) q := by
  simp only [EvenGrid.extend,eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl
  intro p _
  conv_rhs => rw [← recover_low y hy _ (hv (fstHalf p)) q,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end Harborth.EvenGrid
end

/-! ### Bridge -/
section
namespace Harborth.EvenGrid
open Harborth.Lists.Positive.Filtration Common Harborth.Formula Harborth.Straight
noncomputable section
variable {a d n : ℕ}

def labels (i : A (a+d)) : K a d := lam (index a d i)

/-- Remaining dimension loss under the diagonal cut. The auxiliary nodes
need only be distinct. They can be chosen independently of the grid nodes. -/
def CutInputs : Prop := ∀ {a d n : ℕ}, 2 ≤ a → 2 ≤ d → ∀ B : EvenGrid.Table a d n, ∀ b : Fin n,
  ∃ y : Fin n → K a d, Function.Injective y ∧
    let M := (merged (index a d) B).cells.block labels b
    ∀ l i, 1 ≤ i → i < n → dimA B y l i + dimB B y l i ≤
      D y (graphs M) i + D y (dualGraphs M) i + (dimA B y (l+1) i + dimB B y (l+1) i)

theorem table_gap (h : CutInputs) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (B : EvenGrid.Table a d n) (b : Fin n) :
    2*excess (grid b B) - twiceSigma (grid b B) ≤
      2*((OddGrid.fullCount B:ℤ) - H (2*a) (2*d) n) := by
  let : Nonempty (T a d ⊕ T a d) := ⟨.inl (.inl ⟨0,by omega⟩)⟩
  let : Infinite (K a d) :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (T a d ⊕ T a d) F) (K a d))
  obtain ⟨y,hy,g⟩ := h ha hd B b
  have hx : AlgebraicIndependent F (labels (a:=a) (d:=d)) :=
    (independent_nodes a d).comp (fun i => .inr (index a d i))
      (Sum.inr_injective.comp (index a d).injective)
  have steps : Steps (grid b B) y ((merged (index a d) B).cells.block labels b)
      (dimA B y) (dimB B y) :=
    ⟨fun l => by rw [dimA,dimB,D_zero,D_zero,add_zero],
      evalA B b hy,evalB B b hy,g⟩
  rw [full_count B b]
  exact reduction _ _ b (by omega) hx hy steps (mixed_count B y hy b (Nat.div_le_self n 2))

end
end Harborth.EvenGrid
end

/-! ### Face -/
section
namespace Harborth.EvenGrid
open Common Finset Polynomial Harborth.Lists.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ}
def front (t : ℕ) (f : PolyBox a d j) (i : Left (a+d) t) : (K a d)[X] :=
  ∑ r : Box a d j, if r.2.2 = i.1 then
     C ((f r).coeff i.2.val) * X ^ (r.1.val + r.2.1.val) else 0

theorem front_low (f : PolyBox a d j) (i : Left (a+d) t) :
    (front t f i).degree < ↑(a+d-1) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro r _
  split
  · rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by norm_cast; omega)
  exact Submodule.zero_mem _

def face (y : Fin n → K a d) (f : PolyBox a d j) (z : K a d) (c : Fin n) (r : T a d) :=
  ∑ i, (f i).eval (y c) * z ^ (i.1.val+i.2.1.val) * lam r ^ i.2.2.val

theorem front_at (y : Fin n → K a d) {f : PolyBox a d j}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (z : K a d) (c : Fin n) (r : T a d) :
    ∑ i : Left (a+d) t, lam r ^ i.1.val * y c ^ i.2.val * (front t f i).eval z =
      face y f z c r := by
  have e (i : Box a d j) : (f i).eval (y c) = ∑ m : Fin t, (f i).coeff m.val * y c ^ m.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp hf i)) (y c)
  simp only [front,eval_finsetSum,mul_sum]
  rw [sum_comm]
  unfold face
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,sum_comm,e,sum_mul,sum_mul]
  apply sum_congr rfl
  intro m _
  simp only [apply_ite (eval z),eval_zero,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,
    eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem restore_pow {k : ℕ} {x : A k → K a d} (hx : Function.Injective x)
    {l : ℕ} (hl : l < k) (z : K a d) :
    ∑ p, (basis x p).eval z * x (fstHalf p)^l = z^l := by
  simpa using restore x hx (X^l) (by rw [degree_X_pow]; exact_mod_cast hl) z

theorem faceA (y : Fin n → K a d) (f : PolyBox a d j) (p : A a) (c : Fin n) (r : T a d) :
    ∑ q, (basis u q).eval (s p) * corner y f p (fstHalf q) c r = face y f (s p) c r := by
  simp only [corner,Cube.value,mul_sum,ev_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,← restore_pow (uy (a:=a) (d:=d)) (show i.2.1.val < d by omega) (s p),
    mul_sum,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem faceB (y : Fin n → K a d) (f : PolyBox a d j) (q : A d) (c : Fin n) (r : T a d) :
    ∑ p, (basis s p).eval (u q) * corner y f (fstHalf p) q c r = face y f (u q) c r := by
  simp only [corner,Cube.value,mul_sum,ev_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,← restore_pow (sx (a:=a) (d:=d)) (show i.1.val < a by omega) (u q),
    sum_mul,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end
end Harborth.EvenGrid
end

/-! ### Back -/
section
namespace Harborth.EvenGrid
open Common Finset Polynomial Harborth.Lists.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ} (B : EvenGrid.Table a d n) (b : Fin n) (y : Fin n → K a d)

def auxA (f : PolyBox a d j) (i : Right (a+d) n t) (p : A a) (q : A d) :=
  xi B b y (.inl p) i.2.val i.1.val (corner y f p q)
def auxB (f : PolyBox a d j) (i : Right (a+d) n t) (p : A a) (q : A d) :=
  xi B b y (.inr q) i.2.val i.1.val (corner y f p q)

def lift (t : ℕ) (f : PolyBox a d j) (aux : Right (a+d) n t → A a → A d → K a d) :
    Vec (a+d) n t (K a d) := Sum.elim (front t f) (fun i => EvenGrid.extend s u (aux i))

theorem lift_width (f : PolyBox a d j) (aux : Right (a+d) n t → A a → A d → K a d) :
    lift t f aux ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ (a+d-1) := by
  apply mem_box.mpr
  rintro (i|i)
  · exact front_low f i
  exact extend_degree sx uy _

def backs (f : PolyBox a d j) (i : Right (a+d) n t) (z : K a d) (r : T a d) :=
  xi B b y r i.2.val i.1.val (face y f z)

theorem backA (hk : 2 ≤ a+d) (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t)
    (i : Right (a+d) n t) (p : A a) :
    (EvenGrid.extend s u (auxA B b y f i)).eval (s p) = backs B b y f i (s p) (.inl p) := by
  rw [atX sx u (auxA B b y f i) (fun q _ hl => liftA B b hk hy hf q i.2.isLt i.1.isLt (by omega))]
  unfold auxA backs
  rw [xi_sum B b y (fun q => (basis u q).eval (s p)) (.inl p) i.2.val i.1.val
    (fun q => corner y f p (fstHalf q))]
  simp_rw [faceA]

theorem backB (hk : 2 ≤ a+d) (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t)
    (i : Right (a+d) n t) (q : A d) :
    (EvenGrid.extend s u (auxB B b y f i)).eval (u q) = backs B b y f i (u q) (.inr q) := by
  rw [atY s uy (auxB B b y f i) (fun p _ hl => liftB B b hk hy hf p i.2.isLt i.1.isLt (by omega))]
  unfold auxB backs
  rw [xi_sum B b y (fun p => (basis s p).eval (u q)) (.inr q) i.2.val i.1.val
    (fun p => corner y f (fstHalf p) q)]
  simp_rw [faceB]

def base (i : Right (a+d) n t) : Right (a+d) n t := (⟨0,by have := i.1.isLt;omega⟩,i.2)

theorem backQ_B (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t)
    (i : Right (a+d) n t) (q : A d) :
    (EvenGrid.extend s u (auxA B b y f i)).eval (u q) + backs B b y f i (u q) (.inr q) =
      lam (.inr q)^i.1.val * ((EvenGrid.extend s u (auxA B b y f (base i))).eval (u q) +
        backs B b y f (base i) (u q) (.inr q)) := by
  have e (h : Right (a+d) n t) :
      (EvenGrid.extend s u (auxA B b y f h)).eval (u q) + backs B b y f h (u q) (.inr q) =
        ∑ p, (basis s p).eval (u q) * gap B b y f (fstHalf p) q h.2.val h.1.val := by
    rw [atY s uy (auxA B b y f h) (fun p _ hi => xi_row B b y f p (.inl p) h.2.val h.1.val (by omega))]
    simp only [gap,mul_add,sum_add_distrib]
    rw [xi_sum B b y (fun p => (basis s p).eval (u q)) (.inr q) h.2.val h.1.val
      (fun p => corner y f (fstHalf p) q)]
    simp_rw [faceB]
    rfl
  rw [e,e,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [gapA B b hy hf (fstHalf p) q i.2.isLt i.1.isLt,mul_left_comm]
  rfl

theorem backQ_A (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t)
    (i : Right (a+d) n t) (p : A a) :
    (EvenGrid.extend s u (auxB B b y f i)).eval (s p) + backs B b y f i (s p) (.inl p) =
      lam (.inl p)^i.1.val * ((EvenGrid.extend s u (auxB B b y f (base i))).eval (s p) +
        backs B b y f (base i) (s p) (.inl p)) := by
  have e (h : Right (a+d) n t) :
      (EvenGrid.extend s u (auxB B b y f h)).eval (s p) + backs B b y f h (s p) (.inl p) =
        ∑ q, (basis u q).eval (s p) * gap B b y f p (fstHalf q) h.2.val h.1.val := by
    rw [atX sx u (auxB B b y f h) (fun q _ hi => xi_col B b y f q (.inr q) h.2.val h.1.val (by omega))]
    simp only [gap,mul_add,sum_add_distrib]
    rw [xi_sum B b y (fun q => (basis u q).eval (s p)) (.inl p) h.2.val h.1.val
      (fun q => corner y f p (fstHalf q)),add_comm]
    simp_rw [faceA]
    rfl
  rw [e,e,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [gapB B b hy hf p (fstHalf q) i.2.isLt i.1.isLt,mul_left_comm]
  rfl

end
end Harborth.EvenGrid
end

/-! ### Read -/
section
namespace Harborth.EvenGrid
open Common Finset Polynomial Harborth.Lists.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ} (y : Fin n → K a d)
def read (j : ℕ) : Vec (a+d) n t (K a d) →ₗ[K a d] (Fin n → Trace a d j → K a d) where
  toFun v c z := ∑ m : Fin t, (v (.inl (z.2,m))).coeff z.1.val * y c ^ m.val
  map_add' := by intros; funext c z; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; funext c z; simp [mul_sum,mul_assoc]

theorem coeff_front (f : PolyBox a d j) (h : Fin (a+d)) (m : Fin t) (z : Fin ((a-j)+(d-j)-1)) :
    (front t f (h,m)).coeff z.val =
    ∑ i, if collapse i = (z,h) then (f i).coeff m.val else 0 := by
  simp only [front,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  by_cases g : i.2.2 = h
  · simp only [g,if_true,coeff_C_mul,coeff_X_pow,Prod.ext_iff,collapse]
    simp [← Fin.val_inj,eq_comm]
  simp [g,collapse]

theorem read_lift {f : PolyBox a d j} (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (aux : Right (a+d) n t → A a → A d → K a d) :
    read y j (lift t f aux) = atNodes y (traceMap a d j) f := by
  funext c z
  have e (i : Box a d j) : (f i).eval (y c) = ∑ m : Fin t, (f i).coeff m.val * y c ^ m.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp hf i)) (y c)
  change ∑ m : Fin t, (front t f (z.2,m)).coeff z.1.val * y c ^ m.val =
    traceMap a d j (ev (y c) f) z
  simp only [coeff_front,traceMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,ev_apply,e,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases g : collapse i = z
  · simp [g]
  simp [g,Ne.symm g,Pi.single_apply]

end
end Harborth.EvenGrid
end

/-! ### Equal -/
section
namespace Harborth.EvenGrid
open Common Finset Polynomial Harborth.Lists.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ} {y : Fin n → K a d}
theorem front_short (f : PolyBox a d j) (i : Left (a+d) t) :
    (front t f i).degree < ↑((a-j)+(d-j)-1) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro r _
  split
  · rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by norm_cast; omega)
  exact Submodule.zero_mem _

theorem equal_front (hy : Function.Injective y) (ht : t ≤ n)
    {f g : PolyBox a d j} (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (hg : g ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (eq : atNodes y (traceMap a d j) f = atNodes y (traceMap a d j) g)
    (i : Left (a+d) t) : front t f i = front t g i := by
  let o : Right (a+d) n t → A a → A d → K a d := 0
  have e := (read_lift y hf o).trans (eq.trans (read_lift y hg o).symm)
  let F (p : PolyBox a d j) : degreeLT (K a d) ((a-j)+(d-j)-1) :=
    ⟨front t p i,mem_degreeLT.mpr (front_short p i)⟩
  suffices H : F f = F g from congrArg Subtype.val H
  apply (degreeLTEquiv _ _).injective
  funext z
  let v (m : Fin t) := (front t f (i.1,m)).coeff z.val - (front t g (i.1,m)).coeff z.val
  have hz : v = 0 := by
    apply recover hy (by simpa using ht)
    intro c
    simp only [v,sub_mul,sum_sub_distrib,sub_eq_zero]
    exact congrFun (congrFun e c) (z,i.1)
  exact sub_eq_zero.mp (congrFun hz i.2)

def xy (r : T a d) : K a d := node (.inl r)
def nodes (i : A (a+d)) : K a d := xy (index a d i)
theorem nodes_inj : Function.Injective (nodes (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp (index a d).injective)

variable (B : EvenGrid.Table a d n) (b : Fin n)
abbrev block := merged (index a d) B
def Qtarget (y : Fin n → K a d) (t : ℕ) := Qspace (block B) labels y b nodes t
def Ptarget (y : Fin n → K a d) (t : ℕ) := Pspace (block B) labels y b nodes t

theorem zero_front (hk : 2 ≤ a+d)
    {v : Vec (a+d) n t (K a d)} (hv : v ∈ Qtarget B b y t)
    (hz : ∀ i, v (.inl i) = 0) : v = 0 := by
  obtain ⟨hw,hu⟩ := mem_space.mp hv
  funext j
  cases j with
  | inl j => exact hz j
  | inr j =>
    let W (h : ℕ) (r : A (a+d)) :=
      if e : h < a+d then (v (.inr (⟨h,e⟩,j.2))).eval (nodes r) else 0
    have rel (h : ℕ) (hh : h < a+d) (r : A (a+d)) :
        W h r = labels r ^ h * W 0 r := by
      have z := (mem_Q (block B) labels y b r _).mp (hu r) (⟨h,hh⟩,j.2)
      simpa only [W,dif_pos hh,dif_pos (show 0 < a+d by omega),diff,ev_apply,hz,eval_zero,
        mul_zero,sum_const_zero,zero_add] using z
    have all := force (index a d) (index a d).injective hk W rel (by
      intro h hh i hi
      simp only [W,dif_pos hh]
      exact low_mu nodes (by omega) nodes_inj (mem_box.mp hw (.inr (⟨h,hh⟩,j.2))) _ hi.le)
    apply eq_of_degrees_lt_of_eval_index_eq univ nodes_inj.injOn
    · exact lt_of_lt_of_le (mem_box.mp hw _) (by rw [card_univ,Fintype.card_fin];norm_cast;omega)
    · rw [Pi.zero_apply,degree_zero]; exact WithBot.bot_lt_coe _
    intro r _
    simpa only [W,dif_pos j.1.isLt,Pi.zero_apply,eval_zero] using all j.1.val j.1.isLt r

end
end Harborth.EvenGrid
end

/-! ### Diff -/
section
namespace Harborth.EvenGrid
open Common Finset Polynomial Harborth.Lists.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ} (B : EvenGrid.Table a d n) (b : Fin n) (y : Fin n → K a d)

theorem labels_weight (r : A (a+d)) :
    weight (labels (a:=a) (d:=d)) r = weight lam (index a d r) := by
  unfold weight
  apply prod_equiv (index a d)
  · intro i
    simp
  · intros; rfl

theorem diff_eval {f : PolyBox a d j}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (aux : Right (a+d) n t → A a → A d → K a d)
    (r : A (a+d)) (i : Right (a+d) n t) :
    diff (block B) labels y b r (ev (nodes r) (lift t f aux)) i =
      (EvenGrid.extend s u (aux i)).eval (nodes r) + backs B b y f i (nodes r) (index a d r) := by
  rw [diff,add_comm]
  congr 1
  simp only [TraceSystem.coeff,sum_mul,ev_apply,lift,Sum.elim_inl]
  rw [sum_comm]
  unfold backs xi
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm,← (index a d).sum_comp]
  refine sum_congr rfl fun p _ => ?_
  rw [← front_at y hf,mul_sum,labels_weight]
  refine sum_congr rfl fun h _ => ?_
  simp only [block,merged,edge,labels,entry]
  ring

theorem front_zeros (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (z : K a d) (r : T a d) (h : ∀ c, face y f z c r = 0) (m : Fin t) :
    ∑ e : Fin (a+d), lam r ^ e.val * (front t f (e,m)).eval z = 0 := by
  let V (m : Fin t) := ∑ e : Fin (a+d), lam r ^ e.val * (front t f (e,m)).eval z
  have hz : V = 0 := by
    apply recover hy (by simpa using ht)
    intro c
    rw [← h c,← front_at y hf,Fintype.sum_prod_type]
    simp only [V,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact congrFun hz m

def LA (t : ℕ) (f : PolyBox a d j) := lift t f (auxA B b y f)
def LB (t : ℕ) (f : PolyBox a d j) := lift t f (auxB B b y f)

theorem pA (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t)
    (r : A (a+d)) (p : A a) (hr : index a d r = .inl p) :
    ev (nodes r) (LA B b y t f) ∈ LinearMap.ker (P (block B) labels y b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,LA,lift,Sum.elim_inl,labels,nodes,hr]
    apply front_zeros y hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show xy (.inl p) = s (d:=d) p from rfl,← faceA]
    exact sum_eq_zero fun q _ => by
      rw [corner,vanA ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [LA,diff_eval B b y (mem_space.mp hf).1,nodes,hr,
      show xy (.inl p) = s (d:=d) p from rfl, backA B b y hk hy hf,CharTwo.add_self_eq_zero]

theorem pB (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t)
    (r : A (a+d)) (q : A d) (hr : index a d r = .inr q) :
    ev (nodes r) (LB B b y t f) ∈ LinearMap.ker (P (block B) labels y b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,LB,lift,Sum.elim_inl,labels,nodes,hr]
    apply front_zeros y hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show xy (.inr q) = u (a:=a) q from rfl,← faceB]
    exact sum_eq_zero fun p _ => by
      rw [corner,vanB ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [LB,diff_eval B b y (mem_space.mp hf).1,nodes,hr,
      show xy (.inr q) = u (a:=a) q from rfl, backB B b y hk hy hf,CharTwo.add_self_eq_zero]

end
end Harborth.EvenGrid
end

/-! ### Join -/
section
namespace Harborth.EvenGrid
open Common Finset Polynomial Harborth.Lists.Positive.Filtration TraceSystem Module
noncomputable section
variable {a d n t j : ℕ} (B : EvenGrid.Table a d n) (b : Fin n) (y : Fin n → K a d)

theorem p_to_q (r : A (a+d)) :
    LinearMap.ker (P (block B) labels y b t r).mulVecLin ≤
      LinearMap.ker (Q (block B) labels y b t r).mulVecLin := by
  intro v h
  rw [mem_Q]
  intro i
  have z := ((mem_P _ _ _ _ _ _).mp h).2
  rw [z,z,mul_zero]

theorem qA (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t) :
    LA B b y t f ∈ Qtarget B b y t := by
  refine mem_space.mpr ⟨lift_width f _,fun r => ?_⟩
  cases hr : index a d r with
  | inl p => exact p_to_q B b y r (pA B b y hk hy ht hf r p hr)
  | inr q =>
    rw [mem_Q]
    intro i
    rw [LA,diff_eval B b y (mem_space.mp hf).1,diff_eval B b y (mem_space.mp hf).1,
      labels,nodes,hr]
    exact backQ_B B b y hy hf i q

theorem qB (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t) :
    LB B b y t f ∈ Qtarget B b y t := by
  refine mem_space.mpr ⟨lift_width f _,fun r => ?_⟩
  cases hr : index a d r with
  | inr q => exact p_to_q B b y r (pB B b y hk hy ht hf r q hr)
  | inl p =>
    rw [mem_Q]
    intro i
    rw [LB,diff_eval B b y (mem_space.mp hf).1,diff_eval B b y (mem_space.mp hf).1,
      labels,nodes,hr]
    exact backQ_A B b y hy hf i p

theorem sup_Q (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n) :
    imageA B y j t ⊔ imageB B y j t ≤ (Qtarget B b y t).map (read y j) := by
  apply sup_le
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,qA B b y hk hy ht f.property,read_lift y (mem_space.mp f.property).1 _⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,qB B b y hk hy ht f.property,read_lift y (mem_space.mp f.property).1 _⟩

theorem inf_P (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n) :
    imageA B y j t ⊓ imageB B y j t ≤ (Ptarget B b y t).map (read y j) := by
  rintro _ ⟨⟨f,rfl⟩,⟨g,he⟩⟩
  have fa := qA B b y hk hy ht f.property
  have gb := qB B b y hk hy ht g.property
  have eq : LA B b y t f.val = LB B b y t g.val := by
    apply sub_eq_zero.mp
    apply zero_front B b hk ((Qtarget B b y t).sub_mem fa gb)
    intro i
    rw [Pi.sub_apply,sub_eq_zero]
    exact equal_front hy ht (mem_space.mp f.property).1 (mem_space.mp g.property).1 he.symm i
  refine ⟨LA B b y t f.val,?_,read_lift y (mem_space.mp f.property).1 _⟩
  refine mem_space.mpr ⟨(mem_space.mp fa).1,fun r => ?_⟩
  cases hr : index a d r with
  | inl p => exact pA B b y hk hy ht f.property r p hr
  | inr q =>
    rw [eq]
    exact pB B b y hk hy ht g.property r q hr

end
end Harborth.EvenGrid
end

/-! ### Final -/
section
namespace Harborth.EvenGrid
open Common Finset Polynomial Harborth.Lists.Positive.Filtration TraceSystem Module
open Harborth.Formula Harborth.Straight
noncomputable section
variable {a d n t j : ℕ} (B : EvenGrid.Table a d n) (b : Fin n) (y : Fin n → K a d)

theorem pair_independent (a d : ℕ) :
    AlgebraicIndependent F (Sum.elim (nodes (a:=a) (d:=d)) labels) := by
  have h := (independent_nodes a d).comp (Sum.map (index a d) (index a d))
    ((Equiv.sumCongr (index a d) (index a d)).injective)
  convert h using 1
  funext i
  cases i <;> rfl

theorem outer_nodes (n : ℕ) (hk : 2 ≤ a+d) :
    ∃ y : Fin n → K a d, Function.Injective y ∧ ∀ i, y i ∈ ground labels := by
  let r : A (a+d) := ⟨0,by omega⟩
  let v := labels (a:=a) (d:=d) r
  have hv : Transcendental F v := (pair_independent a d).transcendental (.inr r)
  refine ⟨fun i => v^i.val,?_,fun i => (ground labels).toSubfield.pow_mem (label_mem _ r) _⟩
  intro i j h
  have eq : (X : F[X])^i.val = X^j.val := by
    apply (transcendental_iff_injective.mp hv)
    simpa using h
  apply Fin.ext
  simpa using congrArg natDegree eq

theorem past (B₀ : Fin n → Submodule (K a d) (Box a d j → K a d))
    (hj : min a d ≤ j) : D y B₀ t = 0 := by
  have u : Subsingleton (space y B₀ t) := by
    refine ⟨fun p q => Subtype.ext (funext fun i => ?_)⟩
    have hx := i.1.isLt
    have hy := i.2.1.isLt
    omega
  unfold D
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem diagonal (hk : 2 ≤ a+d) (hy : Function.Injective y) (hg : ∀ i, y i ∈ ground labels)
    (ht : t ≤ n) :
    dimA B y j t + dimB B y j t ≤
      D y (graphs ((block B).cells.block labels b)) t +
      D y (dualGraphs ((block B).cells.block labels b)) t +
      (dimA B y (j+1) t + dimB B y (j+1) t) := by
  by_cases hj : j < min a d
  · have hl : Function.Injective (labels (a:=a) (d:=d)) := lz.comp (index a d).injective
    let : Module.Finite (K a d) (Qtarget B b y t) := by unfold Qtarget Qspace; infer_instance
    let : Module.Finite (K a d) (Ptarget B b y t) := by unfold Ptarget Pspace; infer_instance
    have q := (Submodule.finrank_mono (sup_Q (j:=j) B b y hk hy ht)).trans
      (Submodule.finrank_map_le _ _)
    have p := (Submodule.finrank_mono (inf_P (j:=j) B b y hk hy ht)).trans
      (Submodule.finrank_map_le _ _)
    have q' := (Int.ofNat_le.mpr q).trans (beforeQ (block B) labels y b nodes hg
      (pair_independent a d) hk hl hy ht)
    have p' := (Int.ofNat_le.mpr p).trans (beforeP (block B) labels y b nodes hg
      (pair_independent a d) hk hl hy ht)
    refine (rest B y hy ht hj).trans ?_
    rw [add_comm (D y (graphs _ ) _)]
    exact add_le_add_left (add_le_add q' p') _
  · unfold dimA dimB
    rw [past y _ (le_of_not_gt hj),past y _ (le_of_not_gt hj),
      past y (localA B (j+1)) (by omega),past y (localB B (j+1)) (by omega)]
    unfold D
    simp only [add_zero]
    positivity

theorem cut_inputs : CutInputs := by
  intro a d n ha hd B b
  obtain ⟨y,hy,hg⟩ := outer_nodes n (show 2 ≤ a+d by omega)
  exact ⟨y,hy,fun _ _ _ ht => diagonal B b y (by omega) hy hg ht.le⟩

end
end Harborth.EvenGrid
end
