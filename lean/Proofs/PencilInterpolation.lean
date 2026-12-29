import PencilDimension
namespace Harborth.BasePaper.Pencil
open Polynomial
noncomputable section

variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]

def series (u : I → K) (d : I → ℕ) : K[X] :=
  ∑ i, C (u i) * X ^ d i

lemma series_eval (u : I → K) (d : I → ℕ) (x : K) :
    (series u d).eval x = ∑ i, u i * x ^ d i := by
  simp [series,eval_finsetSum]

lemma series_coeff (u : I → K) (d : I → ℕ) (k : ℕ) :
    (series u d).coeff k = ∑ i, if d i = k then u i else 0 := by
  simp [series,finsetSum_coeff,eq_comm (a:=k)]

lemma series_zero (u : I → K) (d : I → ℕ) (z : J → K) (hz : Function.Injective z)
    (hj : 0 < Fintype.card J) (bound : ∀ i, d i < Fintype.card J)
    (sample : ∀ j, ∑ i, u i * z j ^ d i = 0) :
    series u d = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hz
  · intro j
    rw [series_eval,sample]
  · have hh : (series u d).natDegree ≤ Fintype.card J - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; have := bound i; omega)
    omega

variable {a b c l m n : ℕ}
def val (f : Mon a b c → K) (x y : K) := ∑ u, f u * (x ^ r u * y ^ s u)

lemma recover [Infinite K] (f : Mon a b c → K) (vanish : ∀ x y, val f x y = 0) : f = 0 := by
  have hh (y : K) : series (fun u => f u * y ^ s u) r = 0 := by
    apply Polynomial.funext
    intro x
    rw [series_eval, eval_zero, ← vanish x y]
    apply Finset.sum_congr rfl
    intros; ring
  funext u
  have z : series (fun v => if r v = r u then f v else 0) s = 0 := by
    apply Polynomial.funext
    intro y
    have h := congrArg (fun p : K[X] => p.coeff (r u)) (hh y)
    simpa [series_eval,series_coeff,ite_mul] using h
  have e := congrArg (fun p : K[X] => p.coeff (s u)) z
  simp only [series_coeff,coeff_zero] at e
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)] at e
  · simpa using e
  · intro v _ ne
    split_ifs with h g
    · exact (ne (Subtype.ext (Prod.ext (Fin.ext g) (Fin.ext h)))).elim
    all_goals rfl

variable (L : Nodes K l m n) {f : Mon a b c → K}
def evalEdge (f : Mon a b c → K) (e : Upper.Edge l m n) := ∑ u, f u * ev L u e

lemma onB (h : evalEdge L f = 0) (bound : a+c < l+n) (j) (y : K) :
    val f (L.t j) y = 0 := by
  have z : series (fun u => f u * L.t j ^ r u) s = 0 := by
    apply series_zero _ _ _ (injB L j)
    · simp; omega
    · intro u; simp [s]; omega
    · intro p
      have e := congrFun h (starB j p)
      simpa only [evalEdge,atB,Pi.zero_apply,mul_assoc] using e
  have e := congrArg (eval y) z
  simpa only [val,series_eval,Polynomial.eval_zero,mul_assoc] using e

lemma onC (h : evalEdge L f = 0) (bound : a+b < l+m) (k) (x : K) :
    val f x (L.w k*x) = 0 := by
  let d (u : Mon a b c) := r u+s u-c
  have eq (u : Mon a b c) : r u+s u = c+d u := by
    have h : c ≤ r u+s u := u.property.1
    unfold d; omega
  have z : series (fun u => f u * L.w k ^ s u) d = 0 := by
    apply series_zero _ _ _ (injC L k)
    · simp; omega
    · intro u
      have h : r u+s u ≤ a+b+c := u.property.2
      simp [d]; omega
    · intro p
      have np : nodeC L k p ≠ 0 := by
        cases p with
        | inl i => exact div_ne_zero (L.ns i) (L.nw k)
        | inr j => exact L.nt j
      apply mul_left_cancel₀ (pow_ne_zero c np)
      rw [mul_zero,Finset.mul_sum]
      have he := congrFun h (starC k p)
      change evalEdge L f _ = 0 at he
      rw [← he]
      apply Finset.sum_congr rfl
      intro u _
      rw [atC,eq,pow_add]; ring
  have e := congrArg (eval x) z
  change (series _ _).eval _ = _ at e
  rw [series_eval,Polynomial.eval_zero] at e
  rw [← mul_zero (x^c), ← e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have a := congrArg (fun m : ℕ => x^m) (eq u)
  simp only [pow_add] at a
  rw [mul_pow]
  linear_combination f u * L.w k ^ s u * a

/-- Interpolate horizontally on the B and C lines. Only finitely many
horizontal levels contain a collision or pass through the origin. -/
theorem eval_zero [Infinite K] (h : evalEdge L f = 0)
    (xcap : b+c < m+n) (ycap : a+c < l+n) (zcap : a+b < l+m) : f = 0 := by
  apply recover
  intro x y
  have z : series (fun u => f u * x ^ r u) s = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    let excluded := insert (0 : K) (Set.range (fun p : Fin m × Fin n => L.w p.2 * L.t p.1))
    have he : excluded.Finite := (Set.finite_range _).insert _
    apply he.infinite_compl.mono
    intro t ht
    have nt : t ≠ 0 := fun e => ht (.inl e)
    have sep (j k) : t / L.w k ≠ L.t j := by
      intro e
      apply ht
      exact .inr ⟨(j,k), (mul_comm _ _).trans ((div_eq_iff (L.nw k)).mp e).symm⟩
    let v : Fin m ⊕ Fin n → K := Sum.elim L.t (fun k => t / L.w k)
    have inj : Function.Injective v := by
      rintro (i|j) (p|q) E
      · exact congrArg Sum.inl (L.ht E)
      · exact ((sep i q) E.symm).elim
      · exact ((sep p j) E).elim
      · apply congrArg Sum.inr
        apply L.hw
        change t / L.w j = t / L.w q at E
        rw [div_eq_div_iff (L.nw j) (L.nw q)] at E
        exact (mul_left_cancel₀ nt E).symm
    have p : series (fun u => f u * t ^ s u) r = 0 := by
      apply series_zero _ _ _ inj
      · simp; omega
      · intro u; simp [r]; omega
      · intro i
        have w : val f (v i) t = 0 := by
          cases i with
          | inl j => exact onB L h ycap j t
          | inr k =>
            have h' := onC L h zcap k (t / L.w k)
            rw [mul_div_cancel₀ _ (L.nw k)] at h'
            exact h'
        rw [← w]
        apply Finset.sum_congr rfl
        intros; ring
    rw [Set.mem_ofPred_eq,IsRoot.def,series_eval]
    have e := congrArg (eval x) p
    simp only [series_eval,Polynomial.eval_zero] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intros; ring
  simpa only [series_eval,Polynomial.eval_zero,val,mul_assoc] using congrArg (eval y) z

theorem eval_inj [Infinite K] (xcap : b+c < m+n) (ycap : a+c < l+n) (zcap : a+b < l+m) :
    Function.Injective (evalEdge L (a:=a) (b:=b) (c:=c)) := by
  intro f g h
  apply sub_eq_zero.mp
  apply eval_zero L _ xcap ycap zcap
  funext e
  simpa only [evalEdge, Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply]
    using sub_eq_zero.mpr (congrFun h e)
#print axioms recover
#print axioms onC
#print axioms eval_inj
end
end Harborth.BasePaper.Pencil
