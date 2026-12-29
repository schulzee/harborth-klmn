import FourColumnTriMatrix
import FourColumnInversionDefs

/-! §6 Step 1, both directions of the triangular change in characteristic two.
The same transition preserves k+k' ≥ 2h+1 on both sides of the change. -/
namespace Harborth.BasePaper.Spoke.Four
open Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

theorem orig_eq (p : I a h) (hp : h ≤ p.k+1) (t s : K) (hne : 1+s/t ≠ 0) :
    orig p t s = (1+s/t)*gg p t s := by
  rw [orig,gg,add_comm (s/t) 1,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hne),
    mul_assoc _ ((1+s/t)^col p),← pow_add,show col p+h = p.k+1 by unfold col; omega,
    pow_succ]
  ring

lemma active {p q : I a h} (e : 2*h+1 ≤ p.k+q.k) : h ≤ p.k+1 ∧ h ≤ q.k+1 := by
  have := p.hk
  have := q.hk
  omega

lemma transform_support {U : I a h → I a h → K} (sp : Supported U) :
    Supported (transform U) := by
  intro p q ne
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  have l := transition_le (right_ne_zero_of_mul (left_ne_zero_of_mul hj))
  have r := transition_le (right_ne_zero_of_mul hj)
  exact le_trans (sp i j (left_ne_zero_of_mul (left_ne_zero_of_mul hj))) (Nat.add_le_add l r)

lemma raised (p : I a h) (hp : h ≤ p.k+1) {n : ℕ} (hn : n ≤ gap p) :
    col (raise p n) = col p + n ∧
    hor (raise p n) = (p.j-2) + (gap p - n) := by
  have := p.hk
  unfold hor col raise
  simp only [min_eq_left hn]
  unfold gap at *
  omega

theorem expand_tilt [CharP K 2] (p : I a h) (hp : h ≤ p.k+1) (t s : K) :
    ∑ q, transition p q * tilt q t s = orig p t s := by
  rw [transition_eval]
  have e : (1+s/t)+s/t = 1 := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  calc
    _ = orig p t s * ((1+s/t)+s/t)^gap p := by
      rw [add_pow,mul_sum]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hc,hy⟩ := raised p hp (Nat.le_of_lt_succ (mem_range.mp hn))
      rw [tilt,hc,hy,show (raise p n).j = p.j from rfl,orig,pow_add,pow_add]
      ring
    _ = _ := by rw [e,one_pow,mul_one]

theorem expand_orig [CharP K 2] (p : I a h) (hp : h ≤ p.k+1) (t s : K) :
    ∑ q, transition p q * orig q t s = tilt p t s := by
  rw [transition_eval]
  have e : (1+s/t)+1 = s/t := by rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    _ = orig p t s * ((1+s/t)+1)^gap p := by
      rw [add_pow,mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hc := (raised p hp (Nat.le_of_lt_succ (mem_range.mp hn))).1
      rw [orig,hc,show (raise p n).j = p.j from rfl,orig,pow_add,one_pow]
      ring
    _ = _ := by
      have hy : hor p = p.j-2 + gap p := by
        have := p.hk; unfold hor col gap; omega
      rw [tilt,hy,pow_add,e,orig]
      ring

theorem triangular [CharP K 2] (U : I a h → I a h → K) (ne : U ≠ 0) (sp : Supported U)
    (sym : ∀ p q, U p q = U q p) :
    ∃ A : I a h → I a h → K, A ≠ 0 ∧ Supported A ∧ (∀ p q, A p q = A q p) ∧
    ∀ t s v y : K, ∑ p, ∑ q, A p q * tilt p t s * tilt q v y =
      ∑ p, ∑ q, U p q * orig p t s * orig q v y := by
  refine ⟨transform U,transform_ne U ne,transform_support sp,transform_sym U sym,?_⟩
  intro t s v y
  rw [transform_eval U (fun p => tilt p t s) (fun q => tilt q v y)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases z : U p q = 0
  · simp [z]
  obtain ⟨a,b⟩ := active (sp _ _ z)
  rw [expand_tilt p a,expand_tilt q b]

#print axioms orig_eq
#print axioms expand_orig
#print axioms triangular
end
end Harborth.BasePaper.Spoke.Four
