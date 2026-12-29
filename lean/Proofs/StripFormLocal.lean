import StripFormEdge
import StripTests
import StripSlope
import StripParLocalGen

/-! Card 120. Localize an abstract pairing with a linear order at C. -/
namespace Harborth.BasePaper.Pencil.Strip.Radial
open Harborth.Upper Harborth.Ribbon Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n a b c : ℕ}
    (L : Nodes K l m n) (R : Parallel.Form K l m n)
set_option maxHeartbeats 800000

omit [CharP K 2] in
lemma product {x y : Edge l m n → K}
    (hx : cycle PL.first PL.lastV x) (hy : cycle PL.first PL.lastV y) :
    ∑ e, ∑ d, x e * y d * R.matrix e d = 0 := by
  apply R.ortho (fun e d => x e * y d)
  · exact fun e => TripArc.Stars.cycle_mul hy (x e)
  · intro d
    simpa only [mul_comm (y d)] using TripArc.Stars.cycle_mul hx (y d)

omit [CharP K 2] in
lemma contraction {Q : Collision.Poly K} (hQ : Support a b c Q)
    {g f} (hg : Test L a b c g) (hf : Test L a b c f) :
    ∑ e, ∑ d, μ L e * μ L d * value Q (point L e) (point L d) *
      g e * f d * R.matrix e d = 0 := by
  simp only [expansion,mul_sum,sum_mul]
  conv_lhs => enter [2,e]; rw [sum_comm]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  obtain ⟨u,v⟩ := hQ m (MvPolynomial.mem_support_iff.mp hm)
  have z := product R (hg (index u)) (hf (index v))
  rw [← mul_zero (MvPolynomial.coeff m Q),← z,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [ev,index,r,s]
  ring

variable {Q : Collision.Poly K}
    (inj : Function.Injective (fun ij : Fin l × Fin m => L.s ij.1 / L.t ij.2))
    (h : Contact L R (δC K * Q)) (diag : ∀ e, value Q (point L e) (point L e) = 0)
include inj h diag

lemma off_star {e d} (q : value Q (point L e) (point L d) ≠ 0) (meet : Parallel.Hit R e d) :
    ∃ k i j, e = starC k i ∧ d = starC k j := by
  apply star_of_deltaC L inj (fun eq => q (by rw [eq,diag]))
  have z := h e d meet
  unfold value at z
  rw [map_mul] at z
  exact (mul_eq_zero.mp z).resolve_right q

lemma local_sum (hQ : Support a b c Q) (k : Fin n) (r t : ℕ)
    {g f} (hg : Test L a b c g) (hf : Test L a b c f)
    (away : ∀ u, u ≠ k → ∀ p q, g (starC u p) * f (starC u q) = 0)
    (gp : ∀ p, g (starC k p) = (point L (starC k p)).1 ^ r)
    (fp : ∀ p, f (starC k p) = (point L (starC k p)).1 ^ t) :
    (∑ i, ∑ j, if R.ord k i < R.ord k j then
      μ L (starC k i) * μ L (starC k j) * value Q (point L (starC k i)) (point L (starC k j)) *
      (point L (starC k i)).1 ^ r * (point L (starC k j)).1 ^ t else 0) = 0 := by
  let F := fun e d => μ L e * μ L d * value Q (point L e) (point L d) *
      g e * f d * R.matrix e d
  have supp : ∀ e d, F e d ≠ 0 → ∃ p q, e = starC k p ∧ d = starC k q := by
    intro e d nz
    have mat : R.matrix e d ≠ 0 := fun he => nz (by simp [F,he])
    have val : value Q (point L e) (point L d) ≠ 0 := fun he => nz (by simp [F,he])
    obtain ⟨u,p,q,rfl,rfl⟩ := off_star L R inj h diag val (.inr mat)
    by_cases eq : u = k
    · subst u; exact ⟨p,q,rfl,rfl⟩
    exfalso
    apply nz
    dsimp [F]
    rw [mul_assoc _ (g _) (f _),away u eq,mul_zero,zero_mul]
  refine Eq.trans ?_ ((Parallel.on_star k F supp).trans (contraction L R hQ hg hf))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases ne : i = j
  · subst j
    simp [F,diag]
  simp only [F,R.order k i j ne,gp,fp,mul_ite,mul_one,mul_zero]

#print axioms local_sum
end
end Harborth.BasePaper.Pencil.Strip.Radial

