import StripDivLinear

/-! Card 120, Lemma 1(i–ii), divisibility on the three strips.
For δC even the pairs of a common finite slope suffice. -/
namespace Harborth.BasePaper.Pencil.Strip
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {J : Collision.Poly K}

lemma Vanishes.at_eval {δ : Collision.Poly K} (h : Vanishes δ J) (x : Fin 4 → K)
    (e : eval x δ = 0) : eval x J = 0 := by
  have a : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  have t := h (x 0,x 1) (x 2,x 3)
  unfold value at t
  simpa only [a] using t (by simpa only [a] using e)

variable [Infinite K]

private lemma simple {i j : Fin 4} (ne : j ≠ i) (h : Vanishes (X i + X j) J) :
    X i + X j ∣ J := by
  obtain ⟨n,d⟩ := linear_dvd i 1 (X j) (by simp) (by simp [ne]) one_ne_zero J
    (fun x _ e => h.at_eval x (by simpa only [one_mul] using e))
  simpa using d

lemma δA_dvd (h : Vanishes (δA K) J) : δA K ∣ J :=
  simple (i:=1) (j:=3) (by decide) h

lemma δB_dvd (h : Vanishes (δB K) J) : δB K ∣ J :=
  simple (i:=0) (j:=2) (by decide) h

variable [CharP K 2]

lemma δC_dvd_of_lines (h : ∀ u v w : K, value J (u,w*u) (v,w*v) = 0) : δC K ∣ J := by
  have nd : ¬ X (0 : Fin 4) ∣ δC K := by
    rintro ⟨Q,e⟩
    have bad := congrArg (eval ![(0:K),1,1,0]) e
    simp [δC] at bad
  obtain ⟨n,d⟩ := linear_dvd 3 (X 0) (X 2 * X 1) (by simp) (by simp) (X_ne_zero _) J (by
    intro x hx z
    simp only [eval_X] at hx
    simp only [map_add,map_mul,eval_X] at z
    have e : x 0 * x 3 = x 2 * x 1 := sub_eq_zero.mp (by rw [CharTwo.sub_eq_add,z])
    have a : ![x 0,x 1 / x 0 * x 0,x 2,x 1 / x 0 * x 2] = x := by
      funext i
      fin_cases i
      · rfl
      · exact div_mul_cancel₀ _ hx
      · rfl
      · change x 1 / x 0 * x 2 = x 3
        field_simp
        linear_combination -e
    have t := h (x 0) (x 2) (x 1 / x 0)
    unfold value at t
    simpa only [a] using t)
  exact cancel_var nd n d

lemma δC_dvd (h : Vanishes (δC K) J) : δC K ∣ J := by
  apply δC_dvd_of_lines
  intro u v w
  apply h
  simp [value,δC,mul_left_comm,mul_comm,CharTwo.add_self_eq_zero]

#print axioms δC_dvd_of_lines
#print axioms δC_dvd
#print axioms δA_dvd
#print axioms δB_dvd
end
end Harborth.BasePaper.Pencil.Strip
