import TenSquareLift
import TenLow
import TenColumnBase
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

variable (D : Data K 9 10) (J : Arr K)
variable [CharP K 2] (r : Row) (t : Col) (adj : Adjacency D.matrix)
    (tr : (D.along (root r t)).ColumnTrace (m:=4) (n:=5) adj (eval J))
    (F : Col → Tri K 9)
    (fac : ∀ i s y, eval J (D.u i) s (D.u i) y = (s+y)*Tri.value (F i) s y)
variable (A : Polynomial K) (ha : A.natDegree ≤ 2)
variable (n : ℕ) (hn : n ≤ 4)
    (g0 : ∀ q k l : ℕ, q ≤ 4 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => colStrip J 6 s v y * v^q * (s^k*y^l+s^l*y^k)) = 0)
    (d0 : n = 4 → ∀ q k l : ℕ, q ≤ 2 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => A.eval v * colStrip J 5 s v y * v^q * (s^k*y^l+s^l*y^k)) = 0)

lemma other_sum :
    otherW D J r A 4 0 (rowStrip J 5) + otherW D J r A 3 0 (rowStrip J 4) +
      otherW D J r A 3 1 (rowStrip J 5) =
      VV D r (fun u v y => A.eval v * ((∑ i, D.x i) + y) * rowStrip J 5 u v y ^ 2) := by
  simp only [otherW,LinearMap.coe_mk,AddHom.coe_mk,VV,sample,row_top,row_next,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  generalize rowStrip J 5 (D.u i) (D.u j) (D.x a) = H
  generalize rowStrip J 4 (D.u i) (D.u j) (D.x a) = B
  have z := CharTwo.add_self_eq_zero (H * B)
  linear_combination (lagrangeWeight D.u i * lagrangeWeight D.u j * lagrangeWeight D.x a *
    (if vmask D r i j a then 1 else 0) * A.eval (D.u j)) * z

include tr ha hn g0 d0
theorem square (basic : Basic (D.along (root r t)) J) (ind : D.JointIndependent)
    (cap : ∀ f g e h, J f g e h ≠ 0 → e.val+h.val ≤ 6 ∧ e.val+g.val ≤ 6 ∧
      (4 ≤ e.val → f.val ≤ n)) (lo : ∀ U : Col → K → K → K,
      (∀ i s y, eval J (D.u i) s (D.u i) y = (s+y)*U i s y) →
      ∀ i p q, p ≤ 2 → q ≤ 2 → response (R D adj i) D.x (U i) p q = 0) :
    ∃ Q : Col → Tri K 9, (∀ i, Tri.Sym (Q i) ∧ Tri.Width 4 (Q i) ∧
      ∀ s y, eval J (D.u i) s (D.u i) y = (s+y)^2 * Tri.value (Q i) s y) ∧
    (∑ i, lagWt D.u i ^ 2 * A.eval (D.u i) * localSq D.x (R D adj i) (Q i)) =
      VV D r (fun u v y => A.eval v * ((∑ i, D.x i) + y) * rowStrip J 5 u v y ^ 2) := by
  have first := fun i => basic.col_quotient (D.u i)
  unfold Tri.Quot at first
  choose F sy bd wd fac using first
  have ix : Tri.Independent D.x := by
    intro j
    obtain ⟨δ,h,_⟩ := ind (fun a => if j=a then 1 else 0) 0
    exact ⟨δ,h⟩
  have next (i : Col) : Tri.Quot 9 4 (Tri.value (F i)) := by
    have z := odd_alternating (a:=4) D.hx ix (sy i) (bd i) (R D adj i)
      (fun k hk => low_W_diag (D.along (root r t)) adj tr (fun a => Tri.value (F a)) fac i k (by omega))
    exact Tri.divide (sy i) (bd i) (wd i) (Tri.diagonal_coeff D.hx (sy i) (R D adj i) z)
  unfold Tri.Quot at next
  choose Q qs _ qw div using next
  refine ⟨Q,fun i => ⟨qs i,qw i,fun s y => (fac i s y).trans ?_⟩,?_⟩
  · rw [div]; ring
  have lifts := lift_strip D J r t adj tr F fac A ha n hn g0 d0 cap
  rw [← other_sum,← lifts 4 0 5 (by decide) (by decide),
    ← lifts 3 0 4 (by decide) (by decide),← lifts 3 1 5 (by decide) (by decide)]
  simp only [localW,LinearMap.coe_mk,AddHom.coe_mk,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [split (R D adj i) (F i) D J i (Q i) (qw i) (qs i) (sy i) (bd i)
    (fac i) (div i) (fun f g e h nz => (cap f g e h nz).1)
    (lo (fun a => Tri.value (F a)) fac i),mul_add,mul_add]

#print axioms square

end
end Harborth.EvenStage.Ten.Square

