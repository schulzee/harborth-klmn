import TwoEven47Recover
import TwoEven47Samples
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Polynomial Harborth.EvenStage.Positive.Filtration
open Harborth.BasePaper.Pencil (starC)
noncomputable section
variable {a d n j t : ℕ} (B : Table a d n) (b : Fin n) {y : Fin n → K a d}

def xi (y : Fin n → K a d) (z : T a d) (e h : ℕ) (v : Fin n → T a d → K a d) :=
  ∑ c, ∑ r, weight y c * y c ^ e * weight lam r * lam r ^ h *
    entry B (starC b z) (starC c r) * v c r

def corner (y : Fin n → K a d) (f : Box a d j → (K a d)[X]) (p : A a) (q : A d)
    (c : Fin n) (r : T a d) := value (ev (y c) f) p q (lam r)

theorem outer_zero (hy : Function.Injective y) {f : Box a d j → (K a d)[X]}
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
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
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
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

#print axioms triangle_zero
end
end Harborth.TwoEven47
