import Even47CubeBits
namespace Harborth.Even47.Cube
open Finset Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {T I : Type} [DecidableEq T] [Fintype T] [Fintype I]

omit [DecidableEq T] [Fintype T] in
theorem put_inj (x : T → Bool) : Function.Injective (put x) := by
  apply MvPolynomial.rename_injective
  rintro (i|i) (j|j) <;> simp
  exact fun h _ => h

theorem cube_ring (A B : I → (Single T)[X]) (n : ℕ)
    (ha : ∀ i, (A i).natDegree ≤ n) (hb : ∀ i, (B i).natDegree ≤ n)
    (hw : Fintype.card I < 2^(Fintype.card T - (n+n)))
    (hp : ∀ t, ∑ i, eval (label t false) (side A (fun _ => false) i) *
      eval (label t true) (side B (fun _ => true) i) = 0) : shiftQ A B = 0 := by
  classical
  have hq : pairedQ A B = 0 := by
    by_contra he
    have ex : ∃ b, (pairedQ A B).coeff b ≠ 0 := by
      by_contra! h
      exact he (Polynomial.ext fun b => (h b).trans (coeff_zero _).symm)
    let b := Nat.find ex
    have lo : ∀ c < b, (pairedQ A B).coeff c = 0 :=
      fun c hc => by_contra fun h => (Nat.find_min ex hc h)
    have rank := bits_rank A B b lo (Nat.find_spec ex) (fun t => by
      rw [pairedQ,shift_eval]; exact hp t)
    have deg : ((pairedQ A B).coeff b).natDegree ≤ n+n := by
      rw [pairedQ,shift_coeff]
      apply natDegree_sum_le_of_forall_le
      exact fun i _ => natDegree_mul_le.trans (add_le_add (natDegree_map_le.trans (ha i))
        ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (natDegree_map_le.trans (hb i)))))
    exact hw.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le_sub_left deg _)).trans rank)
  apply Polynomial.ext; intro b
  let x := fun _ : T => false
  have e := paired_coeff A B x x b
  rw [hq,coeff_zero,Polynomial.map_zero,shift_coeff] at e
  apply Polynomial.map_injective _ (put_inj x)
  simpa only [shift_coeff,Polynomial.map_sum,Polynomial.map_mul,← hasse_map,side,coeff_zero,
    Polynomial.map_zero] using e.symm

abbrev Fr1 (T : Type) := FractionRing (Single T)
abbrev Fr2 (T : Type) := FractionRing (Double T)
abbrev inc1 (T : Type) := algebraMap (Single T) (Fr1 T)
abbrev inc2 (T : Type) := algebraMap (Double T) (Fr2 T)

def copy (b : Bool) : Fr1 T →+* Fr2 T :=
  IsFractionRing.lift (show Function.Injective ((inc2 T).comp (put (fun _ => b))) from
    (IsFractionRing.injective _ _).comp (put_inj _))

omit [Fintype T] [DecidableEq T] in
theorem copy_inc (b : Bool) (z : Single T) :
    copy b (inc1 T z) = inc2 T (put (fun _ => b) z) := by
  unfold copy inc1
  rw [IsFractionRing.lift_algebraMap]; rfl


omit [DecidableEq T] [Fintype T] in
theorem clear (A : I → (Fr1 T)[X]) (n : ℕ) (ha : ∀ i, (A i).natDegree ≤ n) :
    ∃ c : Fr1 T, c ≠ 0 ∧ ∃ P : I → (Single T)[X], (∀ i, (P i).natDegree ≤ n) ∧
      ∀ i, (P i).map (inc1 T) = C c * A i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Single T)⁰
    (fun j : I × Fin (n+1) => (A j.1).coeff j.2.val)
  choose u hu using hb
  let c := inc1 T b.val
  have h (i : I) (j : Fin (n+1)) : inc1 T (u (i,j)) = c * (A i).coeff j.val := by
    simpa only [Algebra.smul_def] using hu (i,j)
  let P := fun i => ∑ j : Fin (n+1), C (u (i,j)) * X ^ j.val
  refine ⟨c,(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero b.property),P,?_,?_⟩
  · intro i
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  · intro i
    conv_rhs => rw [as_sum_range_C_mul_X_pow' (A i) (Nat.lt_succ_of_le (ha i)), ← Fin.sum_univ_eq_sum_range]
    simp [P,Polynomial.map_sum,h,mul_sum,mul_assoc]

def mark (t : T) : Single T := MvPolynomial.X (.inr t)

omit [Fintype I] [DecidableEq T] [Fintype T] in
theorem side_eval (P : I → (Single T)[X]) (A : I → (Fr1 T)[X]) (c : Fr1 T)
    (h : ∀ i, (P i).map (inc1 T) = C c * A i) (t : T) (i : I) (b : Bool) :
    inc2 T (eval (label t b) (side P (fun _ => b) i)) =
      copy b c * copy b (eval (inc1 T (mark t)) (A i)) := by
  have e : label t b = put (fun _ => b) (mark t) := by simp [label,put,mark]
  rw [e,side,← ev_map,← copy_inc,ev_map,h,eval_mul,eval_C,_root_.map_mul]

theorem cube_field (A B : I → (Fr1 T)[X]) (n : ℕ)
    (ha : ∀ i, (A i).natDegree ≤ n) (hb : ∀ i, (B i).natDegree ≤ n)
    (hw : Fintype.card I < 2^(Fintype.card T - (n+n)))
    (hp : ∀ t, ∑ i, copy false (eval (inc1 T (mark t)) (A i)) *
      copy true (eval (inc1 T (mark t)) (B i)) = 0) :
    shiftQ A B = 0 := by
  obtain ⟨c,hc,P,hd,hP⟩ := clear A n ha
  obtain ⟨d,hd',Q,he,hQ⟩ := clear B n hb
  have hr : shiftQ P Q = 0 := by
    apply cube_ring P Q n hd he hw
    intro t
    apply IsFractionRing.injective (Double T) (Fr2 T)
    change inc2 T _ = inc2 T _
    rw [_root_.map_sum,_root_.map_zero]
    simp only [_root_.map_mul,side_eval P A c hP,side_eval Q B d hQ]
    convert congrArg (fun z => copy false c * copy true d * z) (hp t) using 1
    · simp only [mul_sum]; apply sum_congr rfl; intros; ring
    · simp
  apply Polynomial.ext; intro b
  have e := congrArg (fun p : (Single T)[X][X] => (p.coeff b).map (inc1 T)) hr
  simp only [shift_coeff,Polynomial.map_sum,Polynomial.map_mul,← hasse_map,hP,hQ,
    coeff_zero,Polynomial.map_zero] at e
  rw [shift_coeff,coeff_zero]
  apply (mul_eq_zero.mp (show C (c*d) * (∑ i, A i * hasseDeriv b (B i)) = 0 from ?_)).resolve_left
  · exact C_ne_zero.mpr (mul_ne_zero hc hd')
  rw [← e,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← smul_eq_C_mul d, map_smul,smul_eq_C_mul,_root_.map_mul]
  ring

#print axioms cube_field
end
end Harborth.Even47.Cube
