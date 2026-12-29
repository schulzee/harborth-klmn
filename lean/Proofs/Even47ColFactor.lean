import Even47RowFactor
namespace Harborth.Even47.Limits
open Harborth.EvenStage.OrderOne.Shift LinearMap Finset Polynomial Harborth.Even47.Cube
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {v : Coeff (K a d) (U a d j) a d}

theorem col_limit (ha : 0 < a) (hv : v ∈ limitSpace D j) (hl : v ∈ ker left)
    (q : A d) (h : Fin (a-j)) :
    ∑ m : Fin (d-j), ∑ b : Fin d, u q ^ m.val * u q ^ b.val * right v ((h,m),b) = 0 := by
  obtain ⟨f,p,hf,hp⟩ := lift_limit D j hv
  let y := adjusted (a:=a) (d:=d) (.inr q)
  have hy : Red y (u q) := adjusted_red _
  have ny := hy.ne_zero (u_ne q)
  have eq := congrArg (fun t => (inc (X : (K a d)[X]))^(a-1) * y^(a+d-1) * t) (col_zero hf q h)
  simp only [mul_sum,mul_zero] at eq
  apply Red.eq_zero _ eq
  apply Red.sum
  intro m _
  let i : U a d j := (h,m)
  have each (b : Fin (a+d)) :
      Red (inc X ^ (a-1) * y ^ (a+d-1) * (algebraMap (K a d) (Fr (K a d)) (u q) ^ m.val *
        (zeroShift (.inr q))⁻¹ ^ b.val * f (h,m,b)))
        (u q ^ m.val * u q ^ (a+d-1-b.val) *
          (if hb : a ≤ b.val then right v (i,⟨a+d-1-b.val,by omega⟩) else 0)) := by
    have z := Red.poly (X^(a-1-b.val)*p (i,b))
    rw [← coeff_zero_eq_eval_zero,(residual_limits ha p v (fun t => (hp t.1 t.2).2) i b).2,
      (residual_powers b (f (h,m,b)) _ (hp i b).1).2] at z
    have sh : (if b.val = a-1 then v (i,b) else 0) = 0 := by
      split
      · next e =>
        have t := shared ha hl i
        rwa [show b = ⟨a+d-1-d,by omega⟩ from Fin.ext (by dsimp; omega)]
      · rfl
    rw [sh] at z
    have e : y^(a+d-1-b.val) * y^b.val = y^(a+d-1) := by
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
    change Red (_ * _ * (_ * y⁻¹ ^ b.val * _)) _
    rw [← e,inv_pow]
    convert (((Red.const (u (a:=a) q)).pow m.val).mul (hy.pow (a+d-1-b.val))).mul z using 1
    field_simp
  have total := Red.sum (s:=univ) (fun b _ => each b)
  conv at total => arg 2; rw [Fin.sum_univ_add]
  have e : (∑ b : Fin d, u (a:=a) q ^ m.val * u q ^ b.val * right v (i,b)) =
      ∑ b : Fin d, u q ^ m.val * u q ^ (a+d-1-(a+b.val)) *
        right v (i,⟨a+d-1-(a+b.val),by omega⟩) := by
    rw [← Equiv.sum_comp (Fin.revPerm : Fin d ≃ Fin d)]
    apply sum_congr rfl
    intro b _
    have he : a+d-1-(a+b.val) = (Fin.revPerm b).val := by
      change _ = b.rev.val
      rw [Fin.val_rev]; omega
    simp only [he,Fin.eta]
  rw [show (h,m) = i from rfl,e]
  simpa [Fin.val_castAdd,Fin.val_natAdd,Fin.isLt, Nat.not_le.mpr] using total

theorem col_factor (ha : 0 < a) (hv : v ∈ limitSpace D j) (hl : v ∈ ker left) (h : Fin (a-j)) :
    (X + C (X : (K a d)[X])) ∣ bi (j:=j) (fun m b => right v ((h,m),b)) :=
  factor (x:=u) ((independent_nodes a d).injective.comp
    (show Function.Injective (fun q : A d => (Sum.inl (Sum.inr q) : T a d ⊕ T a d)) by
      intro p q e; simpa using e)) _ (fun q => col_limit ha hv hl q h)

#print axioms col_factor
end
end Harborth.Even47.Limits
