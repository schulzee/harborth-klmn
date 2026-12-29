import ThreeOdd47Recover
import TwoEven47Xi
open Harborth.TwoEven47 (zero_product vanish_split)
namespace Harborth.ThreeOdd47.Mixed
open Harborth.Even47 (F weight)
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
open Harborth.BasePaper.Pencil (starC)
noncomputable section
variable {a d n l m t : ℕ} (B : B1 a d n) (b : Fin n) {u : Fin n → K a d}

def xi (u : Fin n → K a d) (z : T a d) (e h : ℕ) (v : Fin n → T a d → K a d) :=
  ∑ c, ∑ r, weight u c * u c ^ e * weight lam r * lam r ^ h *
    entry B (starC b z) (starC c r) * v c r

def corner (u : Fin n → K a d) (f : Box l m (a+d+1) → (K a d)[X]) (p : O a) (q : O d)
    (c : Fin n) (r : T a d) := value (RingHom.id _) (ev (u c) f) p q r

theorem outer_zero (hy : Function.Injective u) {f : Box l m (a+d+1) → (K a d)[X]}
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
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
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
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

#print axioms triangle_zero
end
end Harborth.ThreeOdd47.Mixed

