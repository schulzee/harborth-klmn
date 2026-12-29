import Even47LeadingMoments
namespace Harborth.Even47.Limits
open Harborth.EvenStage.OrderOne.Shift Finset Harborth.Even47.Cube LinearMap Polynomial
noncomputable section
variable {a d j n e : ℕ} {D : B1 a d} {f : LiftCoef a d j} {v : EvalCoef a d j}
  {p : Coeff (K a d)[X] (U a d j) a d}
set_option maxHeartbeats 1400000

theorem scaledA (ha : 0 < a) (h : Matches f v p) (he : 2*a-1 ≤ n+e)
    (t r : A a) (q : A d) :
    Red (eps (K a d)^n * raw f e (.inl t) r q)
      (uProd a d * (0^(n+e-(2*a-1)) * weight s t * s t ^ e *
        gridValue (left v) (s t) r q)) := by
  have hr := (((eps_red.pow (n+e-(2*a-1))).mul (leadingA (d:=d) t)).mul
    ((adjusted_red (a:=a) (d:=d) (.inl t)).pow e)).mul (beforeA ha h t r q)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel he,pow_add] at hr
  unfold raw
  rw [transformA,mul_pow]
  convert hr using 1
  · ring
  · unfold s; ring

theorem scaledB (ha : 0 < a) (h : Matches f v p) (he : e ≤ a+d-1) (hn : a-1 ≤ n)
    (i : A d) (r : A a) (q : A d) :
    Red (eps (K a d)^n * raw f e (.inr i) r q)
      (uProd a d * (0^(n-(a-1)) * weight u i * u i ^ (a+d-1-e) * wide v i q r)) := by
  have hr := (((eps_red.pow (n-(a-1))).mul (leadingB (a:=a) i)).mul
    ((redB (a:=a) i).pow (e+(a+d-1)))).mul (beforeB h i q r)
  have hne : adjusted (a:=a) (d:=d) (.inr i) ≠ 0 :=
    (adjusted_red _).ne_zero (u_ne _)
  unfold raw
  rw [transformB]
  convert hr using 1
  · rw [transformB,pow_add (adjusted (a:=a) (d:=d) (.inr i))⁻¹,inv_pow _ (a+d-1)]
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hn,pow_add]
    field_simp [hne]
  · have eq : u (a:=a) i ^ (2*(a+d)-2) * (u i)⁻¹ ^ (e+(a+d-1)) =
        u i ^ (a+d-1-e) := by
      rw [inv_pow, ← pow_sub₀ _ (u_ne _) (by omega),
        show 2*(a+d)-2-(e+(a+d-1))=a+d-1-e by omega]
    rw [← eq]; ring

theorem testA (ha : 0 < a) (h : Matches f v p)
    (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (z : Test a d j) (e : Fin a) :
    ∑ t : A a, ∑ r, ∑ q, fixed D z (.inl t) r q *
      (weight s t * s t ^ e.val * gridValue (left v) (s t) r q) = 0 := by
  let x := Sum.elim (fun t r q => weight (s (d:=d)) t * s t ^ e.val *
    gridValue (left v) (s t) r q) (fun (_ : A d) (_ : A a) (_ : A d) => 0)
  have hx : ∀ t r q, Red (eps (K a d)^(2*a-1-e.val) * raw f e.val t r q)
      (uProd a d * x t r q) := by
    rintro (t|i) r q
    · simpa [x,show 2*a-1-e.val+e.val = 2*a-1 by omega] using
        scaledA (n:=2*a-1-e.val) (e:=e.val) ha h (by omega) t r q
    · simpa [x,zero_pow (show 2*a-1-e.val-(a-1) ≠ 0 by omega)] using
        scaledB (n:=2*a-1-e.val) (e:=e.val) ha h (by omega) (by omega) i r q
  simpa [Fintype.sum_sum_type,x] using scaled hf z ⟨e.val,by omega⟩ _ x hx

theorem testB (ha : 0 < a) (h : Matches f v p)
    (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (hv : v ∈ ker left) (z : Test a d j) (e : Fin d) :
    ∑ t : A d, ∑ r, ∑ q, fixed D z (.inr t) r q *
      (weight u t * u t ^ e.val * gridValue (right v) (u t) r q) = 0 := by
  let x := Sum.elim (fun (_ : A a) (_ : A a) (_ : A d) => (0 : K a d))
    (fun t r q => weight (u (a:=a)) t * u t ^ e.val * gridValue (right v) (u t) r q)
  have hx : ∀ t r q, Red (eps (K a d)^(a-1) * raw f (a+d-1-e.val) t r q)
      (uProd a d * x t r q) := by
    rintro (t|i) r q
    · simpa [x,mem_ker.mp hv,gridValue] using
        scaledA (n:=a-1) (e:=a+d-1-e.val) ha h (by omega) t r q
    · simpa [x,wide_eq hv,show a+d-1-(a+d-1-e.val)=e.val by omega] using
        scaledB (n:=a-1) (e:=a+d-1-e.val) ha h (by omega) (by omega) i r q
  simpa [Fintype.sum_sum_type,x] using scaled hf z ⟨a+d-1-e.val,by omega⟩ _ x hx

#print axioms testA
#print axioms testB
end
end Harborth.Even47.Limits
