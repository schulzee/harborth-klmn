import Harborth.Count.Odd.Extension
import Harborth.Count.Even.Quotient
import Harborth.Count.Odd.Division
import Harborth.OneGrid.EvenLifts.Product
import Harborth.Count.Even.Samples

/-!
# The count for an odd grid and an odd third part: Mixed
Paper: Section `sec:count`, Proposition `prop:redfirst`.
Parts: Xi, Link, LiftXi, Cross, Interp, Face, Back, MixedOrthogonal, MixedBound. Last result:
`steps`.
-/

/-! ### Xi -/
section
open Harborth.EvenGrid (zero_product vanish_split)
namespace Harborth.OddGrid.Mixed
open Harborth.Common (F weight)
open Finset Polynomial Harborth.Lists.Positive.Filtration
open Harborth.Chains.Pencil (starC)
noncomputable section
variable {a d n l m t : ℕ} (B : B1 a d n) (b : Fin n) {u : Fin n → K a d}

def xi (u : Fin n → K a d) (z : T a d) (e h : ℕ) (v : Fin n → T a d → K a d) :=
  ∑ c, ∑ r, weight u c * u c ^ e * weight lam r * lam r ^ h *
    entry B (starC b z) (starC c r) * v c r

def corner (u : Fin n → K a d) (f : Box l m (a+d+1) → (K a d)[X]) (p : O a) (q : O d)
    (c : Fin n) (r : T a d) := value (RingHom.id _) (ev (u c) f) p q r

theorem outer_zero (hy : Function.Injective u) {f : Box l m (a+d+1) → (K a d)[X]}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (p : O a) (q : O d) (r : T a d) {e : ℕ} (he : e < n-t) :
    ∑ c, weight u c * u c ^ e * corner u f p q c r = 0 := by
  simp only [corner,value,RingHom.id_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have h := zero_product hy (mem_box.mp hf i)
    (show (X^e : (K a d)[X]).degree < ↑(n-t) by rw [degree_X_pow]; exact_mod_cast he)
  simp only [eval_pow,eval_X] at h
  rw [← zero_mul (x (h:=d) p ^ i.1.val * y (a:=a) q ^ i.2.1.val * lam r ^ i.2.2.val),← h,sum_mul]
  apply sum_congr rfl
  intro c _
  rw [ev_apply]
  ring

theorem label_zero (f : Coef l m a d (K a d)) (p : O a) (q : O d) {h : ℕ} (hh : h < a+d+1) :
    ∑ r, weight lam r * lam r ^ h * value (RingHom.id _) f p q r = 0 := by
  simp only [value,RingHom.id_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have e := low_power (lin (a:=a) (h:=d)) (m:=h+i.2.2.val)
    (by simp only [T,O,Fintype.card_sum,Fintype.card_fin]; omega)
  rw [← zero_mul (f i * x (h:=d) p ^ i.1.val * y (a:=a) q ^ i.2.1.val),← e,sum_mul]
  apply sum_congr rfl
  intro r _
  rw [pow_add]
  ring

theorem triangle_zero (hy : Function.Injective u) {f : Box l m (a+d+1) → (K a d)[X]}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (p : O a) (q : O d) {e h : ℕ} (he : e < n-t) (hh : h < a+d+1) :
    xi B b u (.inl p) e h (corner u f p q) + xi B b u (.inr q) e h (corner u f p q) =
      ∑ c, ∑ r, weight u c * u c ^ e * weight lam r * lam r ^ h *
        entry B (.inl (p,q)) (starC c r) * corner u f p q c r := by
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
    weight u c * u c ^ e * weight lam r * lam r ^ h * corner u f p q c r
  have hl (c : Fin n) : ∑ r, L c r = 0 := by
    rw [← zero_mul (weight u c * u c ^ e),
      ← label_zero (ev (u c) f) p q hh,sum_mul]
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
end Harborth.OddGrid.Mixed
end

/-! ### Link -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.Common (F weight)
open Finset Polynomial Harborth.Lists.Positive.Filtration
open Harborth.Chains.Pencil (starC)
noncomputable section
variable {a d n l m j t : ℕ} (B : B1 a d n) (b : Fin n) {u : Fin n → K a d}
def gap (u : Fin n → K a d) (f : Box l m (a+d+1) → (K a d)[X])
    (p : O a) (q : O d) (e h : ℕ) :=
  xi B b u (.inl p) e h (corner u f p q) + xi B b u (.inr q) e h (corner u f p q)

theorem gap_eq (hy : Function.Injective u) {f : Box l m (a+d+1) → (K a d)[X]}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (p : O a) (q : O d) (z : T a d)
    (van : ∀ c r, r ≠ z → B.bit (.inl (p,q)) (starC c r) = 1 → corner u f p q c r = 0)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d+1) :
    gap B b u f p q e h = lam z ^ h * gap B b u f p q e 0 := by
  unfold gap
  rw [triangle_zero B b hy hf p q he hh,triangle_zero B b hy hf p q he (show 0 < a+d+1 by omega)]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  by_cases ez : r = z
  · subst r
    ring
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with h|h
  · simp [entry,h]
  simp [van c r ez h]

theorem gapA (hy : Function.Injective u) {f : Box (a+1-j) (d-j) (a+d+1) → (K a d)[X]}
    (hf : f ∈ space u (localA (RingHom.id _) B j) t) (p : O a) (q : O d)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d+1) :
    gap B b u f p q e h = lam (.inr q) ^ h * gap B b u f p q e 0 := by
  refine gap_eq B b hy (mem_space.mp hf).1 p q _ ?_ he hh
  intro c r hn hr
  obtain ⟨hs,hz⟩ := (mem_space.mp hf).2 c
  by_cases g : r = .inl p
  · subst r; exact vanA _ hz p q
  exact hs p q r g hn hr

theorem gapB (hy : Function.Injective u) {f : Box (a-j) (d+1-j) (a+d+1) → (K a d)[X]}
    (hf : f ∈ space u (localB (RingHom.id _) B j) t) (p : O a) (q : O d)
    {e h : ℕ} (he : e < n-t) (hh : h < a+d+1) :
    gap B b u f p q e h = lam (.inl p) ^ h * gap B b u f p q e 0 := by
  refine gap_eq B b hy (mem_space.mp hf).1 p q _ ?_ he hh
  intro c r hn hr
  obtain ⟨hs,hz⟩ := (mem_space.mp hf).2 c
  by_cases g : r = .inr q
  · subst r; exact vanB _ hz p q
  exact hs p q r hn g hr

end
end Harborth.OddGrid.Mixed
end

/-! ### LiftXi -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.Common (F weight)
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d j n t v l m : ℕ}
abbrev PolyBox (l m a d : ℕ) := Box l m (a+d+1) → (K a d)[X]

theorem force (hv : 0 < v) (nodes : O v → T a d) (hn : Function.Injective nodes) (hk : 3 ≤ a+d+1)
    (W : ℕ → O v → K a d)
    (h₁ : ∀ h < a+d+1, ∀ i, W h i = lam (nodes i)^h * W 0 i)
    (h₂ : ∀ h < a+d+1, ∀ e < v, ∑ i, weight (fun r => node (.inl (nodes r))) i *
       node (.inl (nodes i))^e * W h i = 0) :
    ∀ h < a+d+1, ∀ i, W h i = 0 := by
  let x (i) := node (.inl (nodes i))
  have hx : Function.Injective x := (independent a d).injective.comp (Sum.inl_injective.comp hn)
  have h := distinguish hv hk nodes hn (fun i => weight x i * W 0 i) (by
    intro e h
    rw [← h₂ h.val h.isLt e.val e.isLt]
    refine sum_congr rfl fun i _ => ?_
    rw [h₁ h.val h.isLt]
    unfold x
    ring)
  intro b hb i
  have z := (mul_eq_zero.mp (show weight x i * W 0 i = 0 from congrFun h i)).resolve_left
    (Common.Ordered.weight_nonzero hx i)
  rw [h₁ b hb,z,mul_zero]

theorem row_low (f : Coef l m a d (K a d)) (p : O a) (r : T a d) {i0 : ℕ} (hl : i0 < 2*d+1-m) :
    ∑ q, weight y q * y q ^ i0 * value (RingHom.id _) f p q r = 0 := by
  simp only [value,RingHom.id_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have z := low_power (yin (a:=a) (h:=d)) (m:=i0+i.2.1.val) (by simp [O];omega)
  rw [← zero_mul (f i*x (h:=d) p^i.1.val*lam r^i.2.2.val),← z,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_add]
  ring

theorem col_low (f : Coef l m a d (K a d)) (q : O d) (r : T a d) {i0 : ℕ} (hl : i0 < 2*a+1-l) :
    ∑ p, weight x p * x p ^ i0 * value (RingHom.id _) f p q r = 0 := by
  simp only [value,RingHom.id_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have z := low_power (xin (a:=a) (h:=d)) (m:=i0+i.1.val) (by simp [O];omega)
  rw [← zero_mul (f i*y (a:=a) q^i.2.1.val*lam r^i.2.2.val),← z,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [pow_add]
  ring

variable (B : B1 a d n) (b : Fin n) (u : Fin n → K a d)
theorem xi_sum {I : Type} [Fintype I] (w : I → K a d)
    (z : T a d) (e h : ℕ) (V : I → Fin n → T a d → K a d) :
    ∑ i, w i * xi B b u z e h (V i) =
      xi B b u z e h (fun c r => ∑ i, w i * V i c r) := by
  simp only [xi,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem xi_row (f : PolyBox l m a d) (p : O a) (z : T a d) (e h : ℕ)
    {i0 : ℕ} (hl : i0 < 2*d+1-m) :
    ∑ q, weight y q * y q ^ i0 * xi B b u z e h (corner u f p q) = 0 := by
  rw [xi_sum B b u (fun q => weight y q * y q ^ i0) z e h (corner u f p)]
  simp only [xi,corner,row_low _ _ _ hl,mul_zero,sum_const_zero]

theorem xi_col (f : PolyBox l m a d) (q : O d) (z : T a d) (e h : ℕ)
    {i0 : ℕ} (hl : i0 < 2*a+1-l) :
    ∑ p, weight x p * x p ^ i0 * xi B b u z e h (corner u f p q) = 0 := by
  rw [xi_sum B b u (fun p => weight x p * x p ^ i0) z e h (fun p => corner u f p q)]
  simp only [xi,corner,col_low _ _ _ hl,mul_zero,sum_const_zero]

end
end Harborth.OddGrid.Mixed
end

/-! ### Cross -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.Common (F weight)
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d j n t v : ℕ}

theorem cross (hv : 0 < v) {I : Type} [Fintype I] (nodes : O v → T a d) (hn : Function.Injective nodes)
    (hk : 3 ≤ a+d+1) (w : I → K a d) (M N : ℕ → I → O v → K a d)
    (h : ∀ e < a+d+1, ∀ p q, M e p q + N e p q =
      lam (nodes q)^e * (M 0 p q + N 0 p q))
    (hm : ∀ e < a+d+1, ∀ p, ∀ i < v, ∑ q, weight (fun r => node (.inl (nodes r))) q *
      node (.inl (nodes q))^i * M e p q = 0)
    (hn' : ∀ e < a+d+1, ∀ q, ∑ p, w p * N e p q = 0) :
    ∀ e < a+d+1, ∀ q, ∑ p, w p * M e p q = 0 := by
  apply force hv nodes hn hk (fun e q => ∑ p, w p * M e p q)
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

variable (B : B1 a d n) (b : Fin n) {u : Fin n → K a d}
theorem liftA (hj : j ≤ min a d) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective u)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space u (localA (RingHom.id _) B j) t)
    (q : O d) {e h i : ℕ} (he : e < n-t) (hh : h < a+d+1) (hi : i < a+j) :
    ∑ p, weight x p * x p ^ i * xi B b u (.inl p) e h (corner u f p q) = 0 := by
  exact cross hd Sum.inr Sum.inr_injective hk (fun p => weight x p * x p ^ i)
    (fun m p q => xi B b u (.inl p) e m (corner u f p q))
    (fun m p q => xi B b u (.inr q) e m (corner u f p q))
    (fun _ hm p q => gapA B b hy hf p q he hm)
    (fun _ _ p _ hi => xi_row B b u f p _ _ _ (by omega))
    (fun _ _ q => xi_col B b u f q _ _ _ (by omega)) h hh q

theorem liftB (hj : j ≤ min a d) (ha : 0 < a) (hk : 3 ≤ a+d+1) (hy : Function.Injective u)
    {f : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space u (localB (RingHom.id _) B j) t)
    (p : O a) {e h i : ℕ} (he : e < n-t) (hh : h < a+d+1) (hi : i < d+j) :
    ∑ q, weight y q * y q ^ i * xi B b u (.inr q) e h (corner u f p q) = 0 := by
  exact cross ha Sum.inl Sum.inl_injective hk (fun q => weight y q * y q ^ i)
    (fun m q p => xi B b u (.inr q) e m (corner u f p q))
    (fun m q p => xi B b u (.inl p) e m (corner u f p q))
    (fun m hm q p => by
      rw [add_comm,add_comm (xi B b u (.inr q) e 0 _)]
      exact gapB B b hy hf p q he hm)
    (fun _ _ q _ hi => xi_col B b u f q _ _ _ (by omega))
    (fun _ _ p => xi_row B b u f p _ _ _ (by omega)) h hh p

end
end Harborth.OddGrid.Mixed
end

/-! ### Interp -/
section
namespace Harborth.OddGrid.Mixed
open Common (weight scalar_test)
open Finset Polynomial
noncomputable section
variable {a d : ℕ} {Z : Type} [Field Z] [CharP Z 2]
abbrev side (a : ℕ) (c : Bool) := a + c.toNat
variable (c : Bool)
def fstHalf {a : ℕ} := Fin.castLE (show side a c ≤ 2*a+1 by cases c <;> simp [side] <;> omega)
def basis (x : O a → Z) (p : Fin (side a c)) := Lagrange.basis univ (x ∘ fstHalf c) p

omit [CharP Z 2] in
theorem restore (x : O a → Z) (hx : Function.Injective x) (f : Z[X]) (hf : f.degree < ↑(side a c))
    (z : Z) : (∑ p, (basis c x p).eval z * f.eval (x (fstHalf c p))) = f.eval z := by
  have hi : Function.Injective (x ∘ fstHalf c) := hx.comp (Fin.castLE_injective _)
  have e := Lagrange.eq_interpolate (s:=univ) hi.injOn
    (f:=f) (by rw [card_univ,Fintype.card_fin]; exact hf)
  conv_rhs => rw [e,Lagrange.interpolate_apply,eval_finsetSum]
  apply sum_congr rfl
  intro p _
  rw [eval_mul,eval_C,mul_comm]
  rfl

theorem recover_low (x : O a → Z) (hx : Function.Injective x) (v : O a → Z)
    (h : ∀ i < 2*a+1-side a c, ∑ p, weight x p * x p ^ i * v p = 0) (q : O a) :
    ∑ p, (basis c x p).eval (x q) * v (fstHalf c p) = v q := by
  obtain ⟨f,⟨hf,hv⟩,_⟩ := (scalar_test hx v (h:=side a c) (by simp [O,side]; cases c <;> simp <;> omega)).mp
    (by simp only [O,Fintype.card_fin];exact fun i hi => h i (by omega))
  simp_rw [← hv]
  exact restore c x hx f hf _

def extend (x : O a → Z) (y : O d → Z) (v : O a → O d → Z) :=
  ∑ p, ∑ q, basis c x p * basis (!c) y q * C (v (fstHalf c p) (fstHalf (!c) q))

omit [CharP Z 2] in
theorem extend_degree {x : O a → Z} {y : O d → Z} (hx : Function.Injective x)
    (hy : Function.Injective y) (v : O a → O d → Z) : (OddGrid.Mixed.extend c x y v).degree < ↑(a+d) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.sum_mem
  intro q _
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_mul_le ..) ?_
  have hx' : Function.Injective (x ∘ fstHalf c) := hx.comp (Fin.castLE_injective _)
  have hy' : Function.Injective (y ∘ fstHalf (!c)) := hy.comp (Fin.castLE_injective _)
  rw [degree_mul,basis,basis,Lagrange.degree_basis hx'.injOn (mem_univ _),
    Lagrange.degree_basis hy'.injOn (mem_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  refine lt_of_le_of_lt (add_le_add le_rfl degree_C_le) ?_
  rw [add_zero,← Nat.cast_add]
  norm_cast
  have hp := p.isLt
  have hq := q.isLt
  have key : side a c + side d (!c) = a+d+1 := by
    cases c <;> simp [side] <;> omega
  omega

theorem atX {x : O a → Z} (hx : Function.Injective x) (y : O d → Z) (v : O a → O d → Z)
    (hv : ∀ q, ∀ i < 2*a+1-side a c, ∑ p, weight x p * x p ^ i * v p q = 0) (p : O a) :
    (OddGrid.Mixed.extend c x y v).eval (x p) = ∑ q, (basis (!c) y q).eval (x p) * v p (fstHalf (!c) q) := by
  simp only [OddGrid.Mixed.extend,eval_finsetSum,eval_mul,eval_C]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  conv_rhs => rw [← recover_low c x hx (fun r => v r (fstHalf (!c) q)) (hv _) p,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem atY (x : O a → Z) {y : O d → Z} (hy : Function.Injective y) (v : O a → O d → Z)
    (hv : ∀ p, ∀ i < 2*d+1-side d (!c), ∑ q, weight y q * y q ^ i * v p q = 0) (q : O d) :
    (OddGrid.Mixed.extend c x y v).eval (y q) = ∑ p, (basis c x p).eval (y q) * v (fstHalf c p) q := by
  simp only [OddGrid.Mixed.extend,eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl
  intro p _
  conv_rhs => rw [← recover_low (!c) y hy _ (hv (fstHalf c p)) q,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end Harborth.OddGrid.Mixed
end

/-! ### Face -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ}
def front (t : ℕ) (f : PolyBox l m a d) (i : Left (a+d+1) t) : (K a d)[X] :=
  ∑ r : Box l m (a+d+1), if r.2.2 = i.1 then
     C ((f r).coeff i.2.val) * X ^ (r.1.val + r.2.1.val) else 0

theorem front_low (hs : l+m ≤ a+d+1) (f : PolyBox l m a d) (i : Left (a+d+1) t) :
    (front t f i).degree < ↑(a+d+1-1) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro r _
  split
  · rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by norm_cast; omega)
  exact Submodule.zero_mem _

def face (w : Fin n → K a d) (f : PolyBox l m a d) (z : K a d) (c : Fin n) (r : T a d) :=
  ∑ i, (f i).eval (w c) * z ^ (i.1.val+i.2.1.val) * lam r ^ i.2.2.val

theorem front_at (w : Fin n → K a d) {f : PolyBox l m a d}
    (hf : f ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ t)
    (z : K a d) (c : Fin n) (r : T a d) :
    ∑ i : Left (a+d+1) t, lam r ^ i.1.val * w c ^ i.2.val * (front t f i).eval z =
      face w f z c r := by
  have e (i : Box l m (a+d+1)) : (f i).eval (w c) = ∑ m : Fin t, (f i).coeff m.val * w c ^ m.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp hf i)) (w c)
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

theorem restore_pow (o : Bool) {k : ℕ} {x : O k → K a d} (hx : Function.Injective x)
    {l : ℕ} (hl : l < side k o) (z : K a d) :
    ∑ p, (basis o x p).eval z * x (fstHalf o p)^l = z^l := by
  simpa using restore o x hx (X^l) (by rw [degree_X_pow]; exact_mod_cast hl) z

theorem faceA (o : Bool) (hm : m ≤ side d o) (w : Fin n → K a d) (f : PolyBox l m a d) (p : O a) (c : Fin n) (r : T a d) :
    ∑ q, (basis o y q).eval (x p) * corner w f p (fstHalf o q) c r = face w f (x p) c r := by
  simp only [corner,value,RingHom.id_apply,mul_sum,ev_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,← restore_pow o (yin (a:=a) (h:=d)) (show i.2.1.val < side d o by omega) (x p),
    mul_sum,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem faceB (o : Bool) (hl : l ≤ side a o) (w : Fin n → K a d) (f : PolyBox l m a d) (q : O d) (c : Fin n) (r : T a d) :
    ∑ p, (basis o x p).eval (y q) * corner w f (fstHalf o p) q c r = face w f (y q) c r := by
  simp only [corner,value,RingHom.id_apply,mul_sum,ev_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,← restore_pow o (xin (a:=a) (h:=d)) (show i.1.val < side a o by omega) (y q),
    sum_mul,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end
end Harborth.OddGrid.Mixed
end

/-! ### Back -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

def auxA (f : PolyBox l m a d) (i : Right (a+d+1) n t) (p : O a) (q : O d) :=
  xi B b w (.inl p) i.2.val i.1.val (corner w f p q)
def auxB (f : PolyBox l m a d) (i : Right (a+d+1) n t) (p : O a) (q : O d) :=
  xi B b w (.inr q) i.2.val i.1.val (corner w f p q)

def lift (o : Bool) (t : ℕ) (f : PolyBox l m a d) (aux : Right (a+d+1) n t → O a → O d → K a d) :
    Vec (a+d+1) n t (K a d) := Sum.elim (front t f) (fun i => OddGrid.Mixed.extend o x y (aux i))

theorem lift_width (o : Bool) (hs : l+m ≤ a+d+1) (f : PolyBox l m a d) (aux : Right (a+d+1) n t → O a → O d → K a d) :
    lift o t f aux ∈ Harborth.Lists.Positive.Filtration.box (K a d) _ (a+d+1-1) := by
  apply mem_box.mpr
  rintro (i|i)
  · exact front_low hs f i
  simpa [lift] using extend_degree o (xin (a:=a) (h:=d)) yin (aux i)

def backs (f : PolyBox l m a d) (i : Right (a+d+1) n t) (z : K a d) (r : T a d) :=
  xi B b w r i.2.val i.1.val (face w f z)

theorem backA (hj : j ≤ min a d) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (p : O a) :
    (OddGrid.Mixed.extend true x y (auxA B b w f i)).eval (x p) = backs B b w f i (x p) (.inl p) := by
  rw [atX true xin y (auxA B b w f i) (fun q _ hl => liftA B b hj hd hk hy hf q i.2.isLt i.1.isLt (by simp [side] at *; omega))]
  unfold auxA backs
  rw [xi_sum B b w (fun q => (basis (!true) y q).eval (x p)) (.inl p) i.2.val i.1.val
    (fun q => corner w f p (fstHalf (!true) q))]
  simp_rw [faceA (!true) (by simp [side]) w f]

theorem backB (hj : j ≤ min a d) (ha : 0 < a) (hk : 3 ≤ a+d+1) (hy : Function.Injective w)
    {f : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space w (localB (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (q : O d) :
    (OddGrid.Mixed.extend false x y (auxB B b w f i)).eval (y q) = backs B b w f i (y q) (.inr q) := by
  rw [atY false x yin (auxB B b w f i) (fun p _ hl => liftB B b hj ha hk hy hf p i.2.isLt i.1.isLt (by simp [side] at *; omega))]
  unfold auxB backs
  rw [xi_sum B b w (fun p => (basis false x p).eval (y q)) (.inr q) i.2.val i.1.val
    (fun p => corner w f (fstHalf false p) q)]
  simp_rw [faceB false (by simp [side]) w f]

def base (i : Right (a+d+1) n t) : Right (a+d+1) n t := (⟨0,by have := i.1.isLt;omega⟩,i.2)

theorem backQ_B (hy : Function.Injective w)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (q : O d) :
    (OddGrid.Mixed.extend true x y (auxA B b w f i)).eval (y q) + backs B b w f i (y q) (.inr q) =
      lam (.inr q)^i.1.val * ((OddGrid.Mixed.extend true x y (auxA B b w f (base i))).eval (y q) +
        backs B b w f (base i) (y q) (.inr q)) := by
  have e (h : Right (a+d+1) n t) :
      (OddGrid.Mixed.extend true x y (auxA B b w f h)).eval (y q) + backs B b w f h (y q) (.inr q) =
        ∑ p, (basis true x p).eval (y q) * gap B b w f (fstHalf true p) q h.2.val h.1.val := by
    rw [atY true x yin (auxA B b w f h) (fun p _ hi => xi_row B b w f p (.inl p) h.2.val h.1.val (by simp [side] at *; omega))]
    simp only [gap,mul_add,sum_add_distrib]
    rw [xi_sum B b w (fun p => (basis true x p).eval (y q)) (.inr q) h.2.val h.1.val
      (fun p => corner w f (fstHalf true p) q)]
    simp_rw [faceB true (by simp [side]) w f]
    rfl
  rw [e,e,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [gapA B b hy hf (fstHalf true p) q i.2.isLt i.1.isLt,mul_left_comm]
  rfl

theorem backQ_A (hy : Function.Injective w)
    {f : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space w (localB (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (p : O a) :
    (OddGrid.Mixed.extend false x y (auxB B b w f i)).eval (x p) + backs B b w f i (x p) (.inl p) =
      lam (.inl p)^i.1.val * ((OddGrid.Mixed.extend false x y (auxB B b w f (base i))).eval (x p) +
        backs B b w f (base i) (x p) (.inl p)) := by
  have e (h : Right (a+d+1) n t) :
      (OddGrid.Mixed.extend false x y (auxB B b w f h)).eval (x p) + backs B b w f h (x p) (.inl p) =
        ∑ q, (basis true y q).eval (x p) * gap B b w f p (fstHalf true q) h.2.val h.1.val := by
    rw [atX false xin y (auxB B b w f h) (fun q _ hi => xi_col B b w f q (.inr q) h.2.val h.1.val (by simp [side] at *; omega))]
    simp only [gap,mul_add,sum_add_distrib]
    rw [xi_sum B b w (fun q => (basis true y q).eval (x p)) (.inl p) h.2.val h.1.val
      (fun q => corner w f p (fstHalf true q)),add_comm]
    simp_rw [faceA true (by simp [side]) w f]
    rfl
  rw [e,e,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [gapB B b hy hf p (fstHalf true q) i.2.isLt i.1.isLt,mul_left_comm]
  rfl

end
end Harborth.OddGrid.Mixed
end

/-! ### MixedOrthogonal -/
section
namespace Harborth.OddGrid.Mixed
open Finset Polynomial Harborth.Lists.Positive.Filtration
open Harborth.Chains.Pencil (starC)
open Harborth.Common (F weight)
open Harborth.EvenGrid (zero_product)
noncomputable section
variable {Z : Type} [Field Z]

theorem rect_zero {I J : Type} [Fintype I] [Fintype J] [CharP Z 2]
    {n t : ℕ} {u : Fin n → Z} (hu : Function.Injective u) (M : Matrix J I Z)
    {f : I → Polynomial Z} {g : J → Polynomial Z}
    (hf : f ∈ box Z I t) (hg : g ∈ box Z J (n-t)) :
    ∑ c, weight u c * (∑ i, (M.mulVecLin (ev (u c) f)) i * ev (u c) g i) = 0 := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h := zero_product hu (mem_box.mp hf j) (mem_box.mp hg i)
  rw [← mul_zero (M i j),← h,mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [ev_apply]
  ring

variable {a h n d : ℕ} (φ : K a h →+* Z)

theorem form_eval (B : B1 a h n) (c : Fin n)
    (f : Coef (a+1) h a h Z) (g : Coef a (h+1) a h Z) :
    ∑ i, (((test B c (a+1) h a (h+1)).map φ).mulVecLin f) i * g i =
    ∑ p, ∑ q, ∑ r, term φ B c f p q r * value φ g p q r := by
  simp only [eval_moments,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  unfold value
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

variable [CharP Z 2] (B : B1 a h (2*d+1)) (u : O d → Z)
variable (f : sourceA φ u) (g : sourceB φ u)

theorem form_zero (hu : Function.Injective u) (b : O d) :
    ∑ c, weight u c * ∑ p, ∑ q, ∑ r,
      term φ B c (ev (u c) f.val) p q r * value φ (ev (u c) g.val) p q r = 0 := by
  have hf := (mem_space.mp f.property).1
  have hg := (mem_space.mp g.property).1
  rw [show d+1=2*d+1-d by omega] at hg
  refine Eq.trans ?_ (rect_zero hu ((test B b (a+1) h a (h+1)).map φ) hf hg)
  refine sum_congr rfl fun c _ => ?_
  rw [← form_eval,hub_test B b c (a+1) h a (h+1) (by omega) (by omega)]

theorem sample_ortho (hu : Function.Injective u) (b : O d) :
    ∑ z : ↥(OddGrid.Mixed.marks B), OddGrid.Mixed.scale φ u z.val * OddGrid.Mixed.samples φ B u f.val z * OddGrid.Mixed.samples φ B u g.val z = 0 := by
  have eq := form_zero φ B u f g hu b
  let v (z : OddGrid.Mixed.Places a h (2*d+1)) := OddGrid.Mixed.scale φ u z *
    value φ (ev (u z.1) f.val) z.2.1 z.2.2.1 z.2.2.2 *
    value φ (ev (u z.1) g.val) z.2.1 z.2.2.1 z.2.2.2
  suffices H : ∑ z ∈ OddGrid.Mixed.marks B, v z = 0 by
    rw [← sum_attach] at H
    exact H
  rw [OddGrid.Mixed.marks,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Eq.trans ?_ eq
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => ?_
  simp only [v,OddGrid.Mixed.scale,term,mask]
  by_cases e : r = .inl p
  · subst r
    simp [vanA φ ((mem_space.mp f.property).2 c) p q]
  by_cases z : r = .inr q
  · subst r
    simp [vanB φ ((mem_space.mp g.property).2 c) p q]
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with k|k
  · simp [k]
  simp only [e,z,k,ne_eq,not_false_eq_true,true_and,if_true,map_one,mul_one]
  ring

end
end Harborth.OddGrid.Mixed
end

/-! ### MixedBound -/
section
namespace Harborth.OddGrid.Mixed
open Harborth.Lists.Positive.Filtration
open Harborth.EvenGrid (graphs dualGraphs)
open Harborth.Common (F A)
noncomputable section
variable {a h d : ℕ} {Z : Type} [Field Z] [Algebra F Z]
variable (φ : K a h →+* Z) (B : B1 a h (2*d+1)) (b : O d) (t : A (k a h) → Z) (u : O d → Z)

def dimA (j : ℕ) := D u (localA φ B j)
def dimB (j : ℕ) := D u (localB φ B j)

def Diagonal : Prop :=
  ∀ j ≤ min a h, ∀ i ≤ d, 0 < i →
  dimA φ B u j i + dimB φ B u j i ≤ dimA φ B u (j+1) i + dimB φ B u (j+1) i +
    (D u (graphs ((cut B).cells.block t b)) i + D u (dualGraphs ((cut B).cells.block t b)) i)

variable [CharP Z 2]

theorem steps [Infinite Z] (hu : Function.Injective u) (diag : Diagonal φ B b t u) :
    Steps B b t u φ (dimA φ B u) (dimB φ B u) := by
  apply row_steps B b t u φ (localA φ B) (localB φ B)
    (fun z : ↥(OddGrid.Mixed.marks B) => OddGrid.Mixed.scale φ u z.val)
    ((OddGrid.Mixed.samples φ B u).domRestrict (sourceA φ u))
    ((OddGrid.Mixed.samples φ B u).domRestrict (sourceB φ u)) hu
  exact {
    card := by rw [Fintype.card_coe,OddGrid.Mixed.marks_card]
    nonzero := fun z => OddGrid.Mixed.scale_ne φ u hu z.val
    orth := fun f g => OddGrid.Mixed.sample_ortho φ B u f g hu b
    kerA := (OddGrid.Mixed.kernels φ B u (rowsA φ 0) d).le
    kerB := (OddGrid.Mixed.kernels φ B u (rowsB φ 0) (d+1)).le
    incA := fun _ hj c => includeA φ B b c hj
    incB := fun _ hj c => includeB φ B b c hj
    diagonal := diag }

end
end Harborth.OddGrid.Mixed
end
