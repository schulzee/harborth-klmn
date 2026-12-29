import TwoEven47Cross
namespace Harborth.TwoEven47
open Even47 Finset Polynomial
noncomputable section
variable {a d : ℕ} {Z : Type} [Field Z] [CharP Z 2]
def fstHalf {a : ℕ} := Fin.castLE (show a ≤ 2*a by omega)
def basis (x : A a → Z) (p : Fin a) := Lagrange.basis univ (x ∘ fstHalf) p

omit [CharP Z 2] in
theorem restore (x : A a → Z) (hx : Function.Injective x) (f : Z[X]) (hf : f.degree < ↑a)
    (z : Z) : (∑ p, (basis x p).eval z * f.eval (x (fstHalf p))) = f.eval z := by
  have hi : Function.Injective (x ∘ fstHalf) := hx.comp (Fin.castLE_injective _)
  have e := Lagrange.eq_interpolate (s:=univ) hi.injOn
    (f:=f) (by rw [card_univ,Fintype.card_fin]; exact hf)
  conv_rhs => rw [e,Lagrange.interpolate_apply,eval_finsetSum]
  apply sum_congr rfl
  intro p _
  rw [eval_mul,eval_C,mul_comm]
  rfl

theorem recover_low (x : A a → Z) (hx : Function.Injective x) (v : A a → Z)
    (h : ∀ i < a, ∑ p, weight x p * x p ^ i * v p = 0) (q : A a) :
    ∑ p, (basis x p).eval (x q) * v (fstHalf p) = v q := by
  obtain ⟨f,⟨hf,hv⟩,_⟩ := (scalar_test hx v (h:=a) (by simp [A];omega)).mp
    (by simp only [A,Fintype.card_fin];exact fun i hi => h i (by omega))
  simp_rw [← hv]
  exact restore x hx f hf _

def extend (x : A a → Z) (y : A d → Z) (v : A a → A d → Z) :=
  ∑ p, ∑ q, basis x p * basis y q * C (v (fstHalf p) (fstHalf q))

omit [CharP Z 2] in
theorem extend_degree {x : A a → Z} {y : A d → Z} (hx : Function.Injective x)
    (hy : Function.Injective y) (v : A a → A d → Z) : (extend x y v).degree < ↑(a+d-1) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.sum_mem
  intro q _
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_mul_le ..) ?_
  have hx' : Function.Injective (x ∘ fstHalf) := hx.comp (Fin.castLE_injective _)
  have hy' : Function.Injective (y ∘ fstHalf) := hy.comp (Fin.castLE_injective _)
  rw [degree_mul,basis,basis,Lagrange.degree_basis hx'.injOn (mem_univ _),
    Lagrange.degree_basis hy'.injOn (mem_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  refine lt_of_le_of_lt (add_le_add le_rfl degree_C_le) ?_
  rw [add_zero,← Nat.cast_add]
  norm_cast
  have hp := p.isLt
  have hq := q.isLt
  omega

theorem atX {x : A a → Z} (hx : Function.Injective x) (y : A d → Z) (v : A a → A d → Z)
    (hv : ∀ q, ∀ i < a, ∑ p, weight x p * x p ^ i * v p q = 0) (p : A a) :
    (extend x y v).eval (x p) = ∑ q, (basis y q).eval (x p) * v p (fstHalf q) := by
  simp only [extend,eval_finsetSum,eval_mul,eval_C]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  conv_rhs => rw [← recover_low x hx (fun r => v r (fstHalf q)) (hv _) p,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem atY (x : A a → Z) {y : A d → Z} (hy : Function.Injective y) (v : A a → A d → Z)
    (hv : ∀ p, ∀ i < d, ∑ q, weight y q * y q ^ i * v p q = 0) (q : A d) :
    (extend x y v).eval (y q) = ∑ p, (basis x p).eval (y q) * v (fstHalf p) q := by
  simp only [extend,eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl
  intro p _
  conv_rhs => rw [← recover_low y hy _ (hv (fstHalf p)) q,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms extend_degree
#print axioms atX
#print axioms atY
end
end Harborth.TwoEven47
