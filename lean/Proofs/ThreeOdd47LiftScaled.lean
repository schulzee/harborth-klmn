import ThreeOdd47LiftValue
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def xprod (a b : ℕ) := ∏ p : O a, x (h:=b) p

lemma xprod_ne (a b : ℕ) : xprod a b ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => x_ne _

lemma weight_swap (i : T b a) : weight (labB (a:=a) (b:=b)) i.swap =
    weight (special (emb a b ∘ y) (emb a b ∘ x) (eps (K a b))) i := by
  have eq (i : T b a) : labB (a:=a) (b:=b) i.swap =
      special (emb a b ∘ y) (emb a b ∘ x) (eps (K a b)) i := by cases i <;> rfl
  simp only [weight,erase_cond]
  rw [← (Equiv.sumComm (O b) (O a)).prod_comp]
  have e (x : T b a) : x.swap = i.swap ↔ x = i := (Equiv.sumComm (O b) (O a)).injective.eq_iff
  simp only [Equiv.sumComm_apply,eq,e]

lemma cutoff_red (v w : K a b) :
    Red (1+eps (K a b) * emb a b v * emb a b w)⁻¹ 1 := by
  have r := Red.one.add ((eps_red.mul (Red.const v)).mul (Red.const w))
  simpa using r.inv (by simp)

lemma red_r (t : O b) : Red (eps (K a b) ^ (2*b) * weight labB (.inr t))
    (weight y t * xprod a b) := by
  have z := scaled_weight_left (emb a b ∘ y) (emb a b ∘ x) (eps (K a b))
    (fun p => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne p)) eps_ne t
  rw [← weight_swap] at z
  simp only [Sum.swap,Sum.elim_inl,Sum.elim_inr] at z
  rw [z]
  have h : Red (∏ q, (1+eps (K a b)*emb a b (y t)*emb a b (x q))⁻¹)
      (∏ _ : O a, (1 : K a b)) := Red.prod fun q _ => cutoff_red _ _
  rw [prod_const_one] at h
  have hh := (Red.const (weight y t * xprod a b)).mul h
  rw [mul_one] at hh
  simpa only [xprod,weight,map_prod,map_mul,map_inv₀,map_add,Function.comp_apply] using hh

lemma red_l (s : O a) : Red (weight labB (.inl s) : Ext a b)
    (weight x s * x s ^ (2*(a+b)) * xprod a b) := by
  have z := scaled_weight_right (emb a b ∘ y) (emb a b ∘ x) (eps (K a b))
    (fun p => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne p)) s
  rw [← weight_swap,add_comm b a] at z
  simp only [Sum.swap,Sum.elim_inl,Sum.elim_inr] at z
  rw [z]
  have h : Red (∏ q, (1+eps (K a b)*emb a b (y q)*emb a b (x s))⁻¹)
      (∏ _ : O b, (1 : K a b)) := Red.prod fun q _ => cutoff_red _ _
  rw [prod_const_one] at h
  have hh := (Red.const (weight x s * x s ^ (2*(a+b)) * xprod a b)).mul h
  rw [mul_one] at hh
  simpa only [xprod,weight,map_prod,map_mul,map_pow,map_inv₀,map_add,Function.comp_apply] using hh

variable {f : ZVec a b} {u : Vec0 a b} {n h : ℕ}
lemma scale_r (k : Normal b f u) (lo : 2*b ≤ n+h) (p : O a) (q t : O b) :
    Red (eps (K a b)^n * (weight labB (.inr t) * labB (.inr t)^h * value labB f p q (.inr t)))
      (xprod a b * 0^(n+h-2*b) * (weight y t * y t ^ h * atPair (p,q) (p,t) (lead0 u))) := by
  have z := (((eps_red.pow (n+h-2*b)).mul (red_r (a:=a) t)).mul
    ((Red.const (y t)).pow h)).mul (lead_eval k p q t)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel lo,pow_add] at z
  convert z using 1
  · simp only [labB,Sum.elim_inr,mul_pow,emb];ring
  ring

lemma scale_l (k : Normal b f u) (lo : b ≤ n) (hh : h ≤ a+b) (p s : O a) (q : O b) :
    Red (eps (K a b)^n * (weight labB (.inl s) * labB (.inl s)^h * value labB f p q (.inl s)))
      (xprod a b * 0^(n-b) * (weight x s * x s ^ (a+b-h) * atPair (p,q) (s,q) (wide0 u))) := by
  have z := (((eps_red.pow (n-b)).mul (red_l (b:=b) s)).mul
    (((Red.const (x s)).inv (x_ne s)).pow (h+(a+b)))).mul (wide_eval k p s q)
  convert z using 1
  · change eps (K a b)^n * (weight labB (.inl s) * (emb a b (x s))⁻¹ ^ h *
        value labB f p q (.inl s)) = _
    rw [pow_add _ h,inv_pow _ (a+b)]
    conv_lhs => lhs; rw [← Nat.sub_add_cancel lo,pow_add]
    have nz := (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne s)
    field_simp
  rw [inv_pow,← mul_assoc,← mul_assoc]
  have eq : x (h:=b) s ^ (2*(a+b)) * (x s ^ (h+(a+b)))⁻¹ = x s ^ (a+b-h) := by
    rw [← pow_sub₀ _ (x_ne s) (by omega),show 2*(a+b)-(h+(a+b))=a+b-h by omega]
  rw [← eq];ring

#print axioms scale_l
#print axioms scale_r

theorem raw_red (G : B1 a b 1) (k : Normal b f u) (lo : b ≤ n)
    (hi : 2*b ≤ n+h) (hh : h ≤ a+b) (e g : ℕ) :
    Red (eps (K a b)^n * raw G labB f e g h)
      (xprod a b * 0^(n-b) * atA G (wide0 u) e g (a+b-h) +
       xprod a b * 0^(n+h-2*b) * atB G (lead0 u) e g h) := by
  simp only [raw,atA,atB,mul_sum,Fintype.sum_sum_type,mul_add,sum_add_distrib]
  apply Red.add
  · apply Red.sum; intro p _
    apply Red.sum; intro q _
    apply Red.sum; intro s _
    have v := (Red.const (base G (.inl s) p q e g)).mul (scale_l k lo hh p s q)
    convert v using 1
    · rw [mul_left_comm]
    unfold base;ring
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  apply Red.sum; intro t _
  have v := (Red.const (base G (.inr t) p q e g)).mul (scale_r k hi p q t)
  convert v using 1
  · rw [mul_left_comm]
  unfold base;ring

#print axioms raw_red

