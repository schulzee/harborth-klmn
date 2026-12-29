import StripDefs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Division

/-! Lemma 1 of strip_v5. Pseudo-division by a linear factor. Multiplying
by powers of the leading coefficient avoids any field of fractions. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Collision MvPolynomial
noncomputable section
variable {K : Type} [Field K]

private def Free (i : Fin 4) (J : Collision.Poly K) :=
  ∀ x : Fin 4 → K, ∀ y : K, eval (Function.update x i y) J = eval x J

private lemma reduce (i : Fin 4) (A B : Collision.Poly K) (ha : Free i A) (hb : Free i B) (J : Collision.Poly K) :
    ∃ (n : ℕ) (Q R : Collision.Poly K), A^n * J = (A * X i + B) * Q + R ∧ Free i R := by
  induction J using MvPolynomial.induction_on with
  | C c => exact ⟨0,0,C c,by simp,fun x y => by simp⟩
  | add p q hp hq =>
    obtain ⟨n,P,R,e,r⟩ := hp
    obtain ⟨m,Q,S,h,s⟩ := hq
    refine ⟨n+m,A^m*P+A^n*Q,A^m*R+A^n*S,?_,?_⟩
    · rw [pow_add]; linear_combination A^m * e + A^n * h
    · intro x y; simp only [map_add,map_mul,map_pow,ha x y,r x y,s x y]
  | mul_X p j hp =>
    obtain ⟨n,Q,R,e,r⟩ := hp
    by_cases h : j = i
    · subst j
      refine ⟨n+1,A*X i*Q+R,-(B*R),?_,?_⟩
      · rw [pow_succ]; linear_combination A * X i * e
      · intro x y; simp only [map_neg,map_mul,hb x y,r x y]
    refine ⟨n,Q*X j,R*X j,?_,?_⟩
    · rw [← mul_assoc,e]; ring
    · intro x y; simp [r x y,h]

variable [Infinite K]

lemma linear_dvd (i : Fin 4) (A B : Collision.Poly K)
    (ha : ∀ x : Fin 4 → K, ∀ y : K, eval (Function.update x i y) A = eval x A)
    (hb : ∀ x : Fin 4 → K, ∀ y : K, eval (Function.update x i y) B = eval x B)
    (nz : A ≠ 0) (J : Collision.Poly K)
    (van : ∀ x : Fin 4 → K, eval x A ≠ 0 → eval x (A * X i + B) = 0 → eval x J = 0) :
    ∃ n : ℕ, (A * X i + B) ∣ A^n * J := by
  obtain ⟨n,Q,R,e,r⟩ := reduce i A B ha hb J
  have z : A * R = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero]
    by_cases h : eval x A = 0
    · rw [h,zero_mul]
    let y := - eval x B / eval x A
    let v := Function.update x i y
    have a : eval v A ≠ 0 := by rwa [ha x y]
    have f : eval v (A * X i + B) = 0 := by
      rw [map_add,map_mul,ha x y,hb x y,eval_X,show v i = y from Function.update_self _ _ _]
      unfold y; field_simp; ring
    have t := congrArg (eval v) e
    rw [map_mul,van v a f,mul_zero,map_add,map_mul,f,zero_mul,zero_add,r x y] at t
    rw [← t,mul_zero]
  exact ⟨n,Q,by rw [e,(mul_eq_zero.mp z).resolve_left nz,add_zero]⟩

omit [Infinite K] in
lemma cancel_var {i : Fin 4} {δ J : Collision.Poly K} (nd : ¬ X i ∣ δ)
    (n : ℕ) (h : δ ∣ X i ^ n * J) : δ ∣ J := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨Q,h⟩ := h
    rw [pow_succ',mul_assoc] at h
    have d : X i ∣ δ * Q := ⟨_,h.symm⟩
    obtain ⟨P,rfl⟩ := (X_prime.dvd_or_dvd d).resolve_left nd
    rw [mul_left_comm δ] at h
    exact ih ⟨P,mul_left_cancel₀ (X_ne_zero i) h⟩

#print axioms linear_dvd
#print axioms cancel_var
end
end Harborth.BasePaper.Pencil.Strip
