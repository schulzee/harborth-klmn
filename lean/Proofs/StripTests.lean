import StripDefs
import CollisionEquivMonomial
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Upper Harborth.Ribbon Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {K : Type} [Field K] {l m n a b c A B C : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def lineProd (T : Finset (Fin n)) (e : Edge l m n) :=
  ∏ k ∈ T, ((point L e).2 + L.w k * (point L e).1)

def probeC (T : Finset (Fin n)) (i j : ℕ) (e : Edge l m n) :=
  lineProd L T e * ((point L e).1 ^ i * (point L e).2 ^ j)

def Test (a b c : ℕ) (g : Edge l m n → K) :=
  ∀ u : Mon a b c, cycle PL.first PL.lastV (fun e => μ L e * ev L u e * g e)

lemma cyc_add {f g : Edge l m n → K}
    (hf : cycle PL.first PL.lastV f) (hg : cycle PL.first PL.lastV g) :
    cycle PL.first PL.lastV (fun e => f e + g e) := by
  intro v
  simp only [show ∀ (p : Prop) [Decidable p] (x y : K), (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) by intros; split <;> simp, sum_add_distrib]
  linear_combination hf v + hg v

variable [CharP K 2]

lemma probe_test (hl : a+A+1=l) (hm : b+B+1=m) (hn : c+C+1=n)
    (T : Finset (Fin n)) (i j : ℕ)
    (hi : i + T.card ≤ B+C) (hj : j + T.card ≤ A+C)
    (lo : C ≤ i+j+T.card) (up : i+j+T.card ≤ A+B+C) :
    Test L a b c (probeC L T i j) := by
  induction T using Finset.induction_on generalizing i j with
  | empty =>
    simp only [card_empty,Nat.add_zero] at *
    let v : Mon A B C := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),lo,up⟩
    intro u
    simp only [probeC,lineProd,prod_empty,one_mul]
    exact product_cycle L hl hm hn u v
  | @insert k T h ih =>
    rw [card_insert_of_notMem h] at hi hj lo up
    intro u
    have h₁ := ih i (j+1) (by omega) (by omega) (by omega) (by omega) u
    have h₂ := ih (i+1) j (by omega) (by omega) (by omega) (by omega) u
    convert cyc_add h₁ (TripArc.Stars.cycle_mul h₂ (L.w k)) using 1
    funext e
    simp only [probeC,lineProd,prod_insert h,pow_succ]
    ring

omit [CharP K 2] in
lemma expansion (Q : Collision.Poly K) (p q : K × K) :
    value Q p q = ∑ m ∈ Q.support, MvPolynomial.coeff m Q *
      (p.1 ^ m 0 * p.2 ^ m 1) * (q.1 ^ m 2 * q.2 ^ m 3) := by
  unfold value
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [map_sum]
  apply sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial,Collision.exp_prod]
  change MvPolynomial.coeff m Q * (p.1 ^ m 0 * (p.2 ^ m 1 * (q.1 ^ m 2 * q.2 ^ m 3))) = _
  ring

def index {i j : ℕ} (h : allowed a b c i j) : Mon a b c :=
  ⟨(⟨i,Nat.lt_succ_of_le h.1⟩,⟨j,Nat.lt_succ_of_le h.2.1⟩),h.2.2⟩

lemma contraction {Q : Collision.Poly K} (hQ : Support a b c Q)
    {g f} (hg : Test L a b c g) (hf : Test L a b c f) :
    ∑ e, ∑ d, μ L e * μ L d * value Q (point L e) (point L d) *
      g e * f d * D.matrix K e d = 0 := by
  simp only [expansion,mul_sum,sum_mul]
  conv_lhs => enter [2,e]; rw [sum_comm]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  obtain ⟨u,v⟩ := hQ m (MvPolynomial.mem_support_iff.mp hm)
  have z := D.matrix_product (hg (index u)) (hf (index v))
  rw [← mul_zero (MvPolynomial.coeff m Q),← z,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [ev,index,r,s]
  ring

#print axioms probe_test
#print axioms contraction
end
end Harborth.BasePaper.Pencil.Strip
