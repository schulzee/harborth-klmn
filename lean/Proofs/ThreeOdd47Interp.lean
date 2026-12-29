import ThreeOdd47Cross
namespace Harborth.ThreeOdd47.Mixed
open Even47 (weight scalar_test)
open Finset Polynomial
noncomputable section
variable {a d : ℕ} {Z : Type} [Field Z] [CharP Z 2]
abbrev side (a : ℕ) (c : Bool) := a + c.toNat
variable (c : Bool)
def fstHalf {a : ℕ} := Fin.castLE (show side a c ≤ 2*a+1 by cases c <;> simp [side] <;> omega)
def basis (x : O a → Z) (p : Fin (side a c)) := Lagrange.basis univ (x ∘ fstHalf c) p

omit [CharP Z 2] in
theorem restore (x : O a → Z) (hx : Function.Injective x) (f : Z[X]) (hf : f.degree < ↑(side a c))
    (z : Z) : (∑ p, (basis c x p).eval z * f.eval (x (fstHalf c p))) = f.eval z := by
  have hi : Function.Injective (x ∘ fstHalf c) := hx.comp (Fin.castLE_injective _)
  have e := Lagrange.eq_interpolate (s:=univ) hi.injOn
    (f:=f) (by rw [card_univ,Fintype.card_fin]; exact hf)
  conv_rhs => rw [e,Lagrange.interpolate_apply,eval_finsetSum]
  apply sum_congr rfl
  intro p _
  rw [eval_mul,eval_C,mul_comm]
  rfl

theorem recover_low (x : O a → Z) (hx : Function.Injective x) (v : O a → Z)
    (h : ∀ i < 2*a+1-side a c, ∑ p, weight x p * x p ^ i * v p = 0) (q : O a) :
    ∑ p, (basis c x p).eval (x q) * v (fstHalf c p) = v q := by
  obtain ⟨f,⟨hf,hv⟩,_⟩ := (scalar_test hx v (h:=side a c) (by simp [O,side]; cases c <;> simp <;> omega)).mp
    (by simp only [O,Fintype.card_fin];exact fun i hi => h i (by omega))
  simp_rw [← hv]
  exact restore c x hx f hf _

def extend (x : O a → Z) (y : O d → Z) (v : O a → O d → Z) :=
  ∑ p, ∑ q, basis c x p * basis (!c) y q * C (v (fstHalf c p) (fstHalf (!c) q))

omit [CharP Z 2] in
theorem extend_degree {x : O a → Z} {y : O d → Z} (hx : Function.Injective x)
    (hy : Function.Injective y) (v : O a → O d → Z) : (extend c x y v).degree < ↑(a+d) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.sum_mem
  intro q _
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_mul_le ..) ?_
  have hx' : Function.Injective (x ∘ fstHalf c) := hx.comp (Fin.castLE_injective _)
  have hy' : Function.Injective (y ∘ fstHalf (!c)) := hy.comp (Fin.castLE_injective _)
  rw [degree_mul,basis,basis,Lagrange.degree_basis hx'.injOn (mem_univ _),
    Lagrange.degree_basis hy'.injOn (mem_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  refine lt_of_le_of_lt (add_le_add le_rfl degree_C_le) ?_
  rw [add_zero,← Nat.cast_add]
  norm_cast
  have hp := p.isLt
  have hq := q.isLt
  have key : side a c + side d (!c) = a+d+1 := by
    cases c <;> simp [side] <;> omega
  omega

theorem atX {x : O a → Z} (hx : Function.Injective x) (y : O d → Z) (v : O a → O d → Z)
    (hv : ∀ q, ∀ i < 2*a+1-side a c, ∑ p, weight x p * x p ^ i * v p q = 0) (p : O a) :
    (extend c x y v).eval (x p) = ∑ q, (basis (!c) y q).eval (x p) * v p (fstHalf (!c) q) := by
  simp only [extend,eval_finsetSum,eval_mul,eval_C]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  conv_rhs => rw [← recover_low c x hx (fun r => v r (fstHalf (!c) q)) (hv _) p,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem atY (x : O a → Z) {y : O d → Z} (hy : Function.Injective y) (v : O a → O d → Z)
    (hv : ∀ p, ∀ i < 2*d+1-side d (!c), ∑ q, weight y q * y q ^ i * v p q = 0) (q : O d) :
    (extend c x y v).eval (y q) = ∑ p, (basis c x p).eval (y q) * v (fstHalf c p) q := by
  simp only [extend,eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl
  intro p _
  conv_rhs => rw [← recover_low (!c) y hy _ (hv (fstHalf c p)) q,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms extend_degree
#print axioms atX
#print axioms atY
end
end Harborth.ThreeOdd47.Mixed

