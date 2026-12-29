import ThreeOdd47MaskPair
import ThreeOdd47TransferSpan

namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

theorem tail_ind (T : Tail a b) (P : ℕ → Prop) (z : ∀ i, T.r i = 0 → P i)
    (step : ∀ i, P (i+1) → P i) (i : ℕ) : P i := by
  obtain ⟨n,h⟩ := T.finite
  suffices ∀ k i, n ≤ i+k → P i from this n i (by omega)
  intro k
  induction k with
  | zero => exact fun i hi => z i (h i (by omega))
  | succ k ih => exact fun i hi => step i (ih (i+1) (by omega))

theorem v_pow (d : ℕ) : (v : Poly a b)^d = mono 0 0 d d := by simp [v,mono,mul_pow]
theorem st_pow (d : ℕ) : rev ((v : Poly a b)^d) = mono d d 0 0 := by rw [v_pow,rev_mono]

theorem wz_mem : (wz : Poly a b) ∈ span a b (fun x y s t => x+s=1 ∧ y+t=1) := by
  rw [show (wz : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 + mono 0 1 1 0 + mono 0 0 1 1 by
    simp [wz,mono]; ring]
  repeat' first | apply Submodule.add_mem | exact mono_mem (by decide)

theorem pre_free {f : Poly a b}
    (h : f ∈ span a b (fun _ _ s t => s+1 < 2*a ∧ t+1 < 2*b)) : M G (wz*f) = 0 := by
  apply free_target
  exact span_mul wz_mem h (by intros; omega)

theorem like_tail (T U : Tail a b) (l : ℕ) (L : Poly a b)
    (early : ∀ d i, i < d → M G (wz * ((v^i * T.e (l+i)) * (L * rev (v^d * U.e d)))) = 0)
    (test : ∀ d, M G (wz * T.r (l+d) * (v^d * (L * rev (v^d * U.e d)))) = 0) :
    M G (wz * L * T.r l * rev (U.r 0)) = 0 := by
  suffices ∀ d, M G (wz * L * T.r l * rev (v^d * U.r d)) = 0 by simpa using this 0
  intro d
  induction d using tail_ind U with
  | z d h => simp [h,rev]
  | step d ih =>
    have hh : ∀ i ≤ d, M G (wz * ((v^i * T.r (l+i)) * (L * rev (v^d * U.e d)))) = 0 := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self => rw [mul_comm (v^d) (T.r _),mul_assoc (T.r _),← mul_assoc]; exact test d
      | of_succ i hi recH =>
        rw [T.recurs (l+i),mul_add,add_mul,mul_add,map_add,early d i hi,zero_add,
          ← mul_assoc (v^i),← pow_succ,Nat.add_assoc]
        exact recH
    rw [U.recurs d,mul_add,← mul_assoc (v^d),← pow_succ,
      show ∀ f g : Poly a b, rev (f+g) = rev f + rev g from fun _ _ => map_add (rename flip) _ _,
      mul_add,map_add,ih,add_zero]
    have h := hh 0 (by omega)
    rw [pow_zero,one_mul,Nat.add_zero,mul_left_comm (T.r l),← mul_assoc,← mul_assoc] at h
    exact h

#print axioms like_tail
end
end Harborth.ThreeOdd47.Slot
