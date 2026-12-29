import StripWindow
import StripDefs
import CollisionEquivMonomial
import PencilStarRankBridge
import PencilStarRankSpokes

/-! Card 120, T1.4. Divide the restriction on a C-star by the
common power of each node. After this normalization the localized
moments are exactly the triangular tests of Lemma 2. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Collision Harborth.Upper MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [Fintype I] {p a b c : ℕ}
set_option maxHeartbeats 1200000

private lemma symmetric_value (Q : Collision.Poly K) (sym : swapSlots Q = Q) (x y : K × K) :
    value Q x y = value Q y x := by
  conv_rhs => rw [← sym]
  unfold value
  rw [as_sum Q]
  simp only [map_sum,swap_monomial,eval_monomial,exp_prod,reverseExp,quad0,quad1,quad2,quad3]
  refine sum_congr rfl fun d _ => ?_
  change coeff d Q * (x.1 ^ d 0 * (x.2 ^ d 1 * (y.1 ^ d 2 * y.2 ^ d 3))) =
    coeff d Q * (y.1 ^ d 2 * (y.2 ^ d 3 * (x.1 ^ d 0 * x.2 ^ d 1)))
  ring

private lemma normalized_sum (A : Star.Data K I (a+b+1) (a+b+1))
    (ne : ∀ i, A.x i ≠ 0) (w : K) (Q : Collision.Poly K) (supp : Support a b c Q)
    (x : K × K) (f : Fin (a+b+1) → K) :
    ∑ j, A.test f j * (value Q x (A.x j,w*A.x j) / (x.1^c * A.x j^c)) = 0 := by
  unfold value
  rw [as_sum Q]
  simp only [map_sum,sum_div,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  have h := (supp d (mem_support_iff.mp hd)).2
  unfold allowed at h
  simp only [Star.Data.test,Star.evalV,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  have z := A.mom (t.val+(d 2+d 3-c)) (by omega)
  let g := f t * coeff d Q * x.1^d 0 * x.2^d 1 * w^d 3 / x.1^c
  rw [← mul_zero g,← z,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial,exp_prod]
  change A.w j * (f t * A.x j ^ t.val) *
    (coeff d Q * (x.1 ^ d 0 * (x.2 ^ d 1 * (A.x j ^ d 2 * (w*A.x j)^d 3))) /
      (x.1^c * A.x j^c)) = _
  rw [pow_add,show A.x j ^ (d 2 + d 3 - c) = A.x j ^ (d 2 + d 3) / A.x j^c by
    rw [div_eq_mul_inv,pow_sub₀ _ (ne j) (by omega)]]
  unfold g
  rw [pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

private lemma triangular (A : Star.Data K I p p) (S : I → I → K)
    (mom : ∀ r t : Fin p, (∑ i, ∑ j, if A.idx i < A.idx j then
      A.w i * A.w j * S i j * A.x i^r.val * A.x j^t.val else 0) = 0)
    (g f : Fin p → K) :
    (∑ i, ∑ j, if A.idx i < A.idx j then A.test g i * A.test f j * S i j else 0) = 0 := by
  let H (i j : I) (r t : Fin p) := g r * f t * (if A.idx i < A.idx j then
      A.w i * A.w j * S i j * A.x i^r.val * A.x j^t.val else 0)
  have expand (i j : I) : (if A.idx i < A.idx j then A.test g i * A.test f j * S i j else 0) =
      ∑ r, ∑ t, H i j r t := by
    by_cases h : A.idx i < A.idx j
    · simp only [H,if_pos h,Star.Data.test,Star.evalV,mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp [H,h]
  have swap (i : I) : (∑ j, ∑ r, ∑ t, H i j r t) = ∑ r, ∑ t, ∑ j, H i j r t := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [expand,swap]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  simp only [H,← mul_sum,mom,mul_zero]

variable [CharP K 2] (L : Nodes K (2*a+1) (2*b+1) (2*(c+1)))
    (D : TripArc.Stars (2*a+1) (2*b+1) (2*(c+1))) (k : Fin (2*(c+1)))

theorem star_moment (Q : Collision.Poly K) (supp : Support a b c Q) (sym : swapSlots Q = Q)
    (diag : ∀ e, value Q (point L e) (point L e) = 0)
    (mom : ∀ i j : ℕ, i ≤ a+b → j ≤ a+b →
      (∑ e, ∑ d, if ordered D (.inr (.inr k)) e d then
        μ L e * μ L d * value Q (point L e) (point L d) *
        (point L e).1^(c+1+i) * (point L d).1^(c+1+j) else 0) = 0)
    (i j : Fin (2*a+1) ⊕ Fin (2*b+1)) :
    value Q (point L (starC k i)) (point L (starC k j)) = 0 := by
  by_cases eq : i = j
  · subst j; exact diag _
  let F := Star.frameC L k
  let hn : c+(c+1)+1 = 2*(c+1) := by omega
  let size : a+b+1+(a+b+1) = degree (l:=2*a+1) (m:=2*b+1) (.inr (.inr k)) := by
    simp only [degree]; omega
  let A := F.data D hn size
  let X := fun i => point L (starC k i)
  have ne (i) : A.x i ≠ 0 := by
    cases i with
    | inl r => exact div_ne_zero (L.ns r) (L.nw k)
    | inr t => exact L.nt t
  have line (i) : X i = (A.x i,L.w k*A.x i) := by
    refine Prod.ext rfl ?_
    cases i with
    | inl r => exact (mul_div_cancel₀ _ (L.nw k)).symm
    | inr t => rfl
  let S := fun i j => value Q (X i) (X j) / (A.x i ^ c * A.x j ^ c)
  have sy (i j) : S i j = S j i := by
    unfold S; rw [symmetric_value Q sym (X i) (X j),mul_comm]
  have sm (i f) : ∑ j, A.test f j * S i j = 0 := by
    rw [← normalized_sum A ne (L.w k) Q supp (X i) f]
    refine sum_congr rfl fun j _ => ?_
    unfold S
    rw [line j]
    rfl
  have test (r t : Fin (a+b+1)) : (∑ i, ∑ j, if A.idx i < A.idx j then
      A.w i * A.w j * S i j * A.x i^r.val * A.x j^t.val else 0) = 0 := by
    have h := mom r.val t.val (by omega) (by omega)
    rw [← F.reduce D] at h
    refine Eq.trans ?_ h
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have e : A.idx u < A.idx v ↔ D.order _ (other _ (F.edge u)) < D.order _ (other _ (F.edge v)) :=
      F.number_lt D size u v
    simp only [e]
    split
    · change (μ L (starC k u) * A.x u^c * A.x u^(c+1)) *
        (μ L (starC k v) * A.x v^c * A.x v^(c+1)) * (value Q (X u) (X v) / (A.x u^c * A.x v^c)) *
          A.x u^r.val * A.x v^t.val =
        μ L (starC k u) * μ L (starC k v) * value Q (X u) (X v) *
          A.x u^(c+1+r.val) * A.x v^(c+1+t.val)
      rw [pow_add (A.x u) (c+1),pow_add (A.x v) (c+1)]
      field_simp [ne]
    · rfl
  have z := window A (by omega) S sy sm (triangular A S test) i j eq
  exact (div_eq_zero_iff.mp z).resolve_right (mul_ne_zero (pow_ne_zero _ (ne i)) (pow_ne_zero _ (ne j)))

#print axioms star_moment
end
end Harborth.BasePaper.Pencil.Strip
