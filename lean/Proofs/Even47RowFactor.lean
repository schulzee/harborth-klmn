import Even47Zero
import Even47Factor
import Even47Leading
namespace Harborth.Even47.Limits
open Harborth.EvenStage.OrderOne.Shift LinearMap Finset Polynomial Harborth.Even47.Cube
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {v : Coeff (K a d) (U a d j) a d}

theorem row_limit (ha : 0 < a) (hv : v ∈ limitSpace D j)
    (r : A a) (m : Fin (d-j)) :
    ∑ h : Fin (a-j), ∑ b : Fin a, s r ^ h.val * s r ^ b.val * left v ((h,m),b) = 0 := by
  obtain ⟨f,p,hf,hp⟩ := lift_limit D j hv
  apply Red.eq_zero _ (row_zero hf r m)
  apply Red.sum
  intro h _
  let i : U a d j := (h,m)
  have each (b : Fin (a+d)) :
      Red (algebraMap (K a d) (Fr (K a d)) (s r) ^ h.val *
        (inc Polynomial.X * zeroShift (.inl r)) ^ b.val * f (h,m,b))
        (s r ^ h.val * s r ^ b.val * (if hb : b.val < a then left v (i,⟨b.val,hb⟩) else 0)) := by
    have z := Red.poly (X^(b.val-(a-1))*p (i,b))
    rw [← coeff_zero_eq_eval_zero,(residual_limits ha p v (fun t => (hp t.1 t.2).2) i b).1,
      (residual_powers b (f (h,m,b)) _ (hp i b).1).1] at z
    rw [mul_pow]
    convert ((Red.const (s (d:=d) r)).pow h.val |>.mul
      ((adjusted_red (a:=a) (d:=d) (.inl r)).pow b.val)).mul z using 1
    · unfold zeroShift adjusted eps; ring
    · rfl
  have total := Red.sum (s:=univ) (fun b _ => each b)
  conv at total => arg 2; rw [Fin.sum_univ_add]
  simpa [Fin.val_castAdd,Fin.val_natAdd,Fin.isLt,i] using total

theorem row_factor (ha : 0 < a) (hv : v ∈ limitSpace D j) (m : Fin (d-j)) :
    (X + C (X : (K a d)[X])) ∣ bi (j:=j) (fun h b => left v ((h,m),b)) :=
  factor (x:=s) ((independent_nodes a d).injective.comp
    (show Function.Injective (fun p : A a => (Sum.inl (Sum.inl p) : T a d ⊕ T a d)) by
      intro p q e; simpa using e)) _ (fun r => row_limit ha hv r m)

#print axioms row_factor
end
end Harborth.Even47.Limits
