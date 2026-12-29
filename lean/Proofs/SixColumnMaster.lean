import SixColumnDetector
import SixColumnBase

/-! Restricted master equation (A.4). Take four derivations *before*
the first-slot boundary expansion. The derivative of the unexpanded
lift is again an unexpanded lift, so no boundary polynomials occur. -/
namespace Harborth.SixColumn
open Harborth.EvenScalar Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {n a : ℕ}

def independent (W : Nodes K n) :=
  ∀ (v : Fin n → K) (w : Fin 6 → K), ∃ D : Derivation ℤ K K,
    (∀ r, D (W.s r) = v r) ∧ (∀ i, D (W.u i) = w i)

def Binary (P : Grid n K) := ∀ r t i j, P r t i j ^ 2 = P r t i j

def total (W : Nodes K n) (P J : Grid n K) :=
  ∑ r, ∑ t, ∑ i, ∑ j, wt W.s r * wt W.s t * (wt W.u i * wt W.u j) *
    P r t i j * J r t i j

def test (W : Nodes K n) (P J : Grid n K) : Tests K :=
  fun p q k l => total W P (fun r t i j =>
    J r t i j * W.u i ^ p * W.u j ^ q * W.s r ^ k * W.s t ^ l)

def detect (W : Nodes K n) (C J : Grid n K) (k l : ℕ) (i : Fin 6) :=
  response W.s (slice C i i) (slice J i i) k l

def lhs (W : Nodes K n) (C J : Grid n K) :=
  ∑ i, wt W.u i ^ 2 * W.u i * value W.s
    (fun r t => C r t i i * W.s r * J r t i i ^ 2)

def rhs (W : Nodes K n) (P J : Grid n K) :=
  total W P (fun r t i j => W.u i * (W.s r + W.s t) * J r t i j ^ 2)

variable [CharP K 2] {W : Nodes K n} {C P J : Grid n K}

lemma pair_deriv {m : ℕ} {x : Fin m → K} (hx : Function.Injective x)
    {k l : ℕ} (hk : 2*k ≤ m) (hl : 2*l+1 < m)
    (D E : Derivation ℤ K K) (ev : ∀ i, D (x i) = wt x i * x i ^ (2*k))
    (od : ∀ i, E (x i) = wt x i * x i ^ (2*l+1))
    (i j : Fin m) (v : K) :
    E (D (wt x i * wt x j * x i * v^2)) =
      (wt x i * wt x j * v * x i ^ k * x j ^ l)^2 := by
  rw [d_even hx hk D ev,d_odd hx hl E od]
  unfold wt; ring

omit [CharP K 2] in
lemma hold (D E : Derivation ℤ K K) (b x : K) (d : D b = 0) (e : E b = 0) :
    E (D (b*x)) = b * E (D x) := by
  rw [D.leibniz,d,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,E.leibniz,e]
  simp

lemma master (ind : independent W) (bc : Binary C) (bp : Binary P)
    (z : lhs W C J = rhs W P J)
    (p q k l : ℕ) (hp : p ≤ 3) (hq : q ≤ 2) (hk : 2*k < n) (hl : 2*l+1 < n) :
    moment W.u (wt W.u) (detect W C J k l) (p+q) =
      test W P J p q k l + test W P J p q l k := by
  obtain ⟨D,ds,du⟩ := ind (fun r => wt W.s r * W.s r ^ (2*k)) (fun _ => 0)
  obtain ⟨E,es,eu⟩ := ind (fun r => wt W.s r * W.s r ^ (2*l+1)) (fun _ => 0)
  obtain ⟨A,_,au⟩ := ind (fun _ => 0) (fun i => wt W.u i * W.u i ^ (2*p))
  obtain ⟨B,_,bu⟩ := ind (fun _ => 0) (fun i => wt W.u i * W.u i ^ (2*q+1))
  have fixed (F : Derivation ℤ K K) (h : ∀ i, F (W.u i) = 0) (i j) :
      F (wt W.u i * wt W.u j * W.u i) = 0 := by
    unfold wt
    rw [F.leibniz,F.leibniz,d_const W.hu F h,d_const W.hu F h,h]
    simp
  have left : B (A (E (D (lhs W C J)))) =
      (moment W.u (wt W.u) (detect W C J k l) (p+q))^2 := by
    simp only [lhs,value,moment,detect,response,MM,M,Finset.mul_sum,Finset.sum_mul,
      map_sum,CharTwo.sum_sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [pow_two (wt W.u i),hold D E _ _ (fixed D du i i) (fixed E eu i i)]
    rw [show wt W.s r * (wt W.s t * (C r t i i * W.s r * J r t i i ^ 2)) =
      wt W.s r * wt W.s t * W.s r * (C r t i i * J r t i i)^2 by rw [mul_pow,bc]; ring,
      pair_deriv W.hs hk.le hl D E ds es,pair_deriv W.hu (by omega : 2*p ≤ 6)
        (by omega : 2*q+1 < 6) A B au bu,pow_add]
    unfold slice; ring
  apply frobenius_inj K 2
  simp only [frobenius_def]
  rw [← left,z]
  simp only [rhs,total,test,map_sum,CharTwo.add_sq,CharTwo.sum_sq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show wt W.s r * wt W.s t * (wt W.u i * wt W.u j) * P r t i j *
      (W.u i * (W.s r + W.s t) * J r t i j ^ 2) =
      wt W.u i * wt W.u j * W.u i * (wt W.s r * wt W.s t * (W.s r + W.s t) *
        (P r t i j * J r t i j)^2) by rw [mul_pow,bp]; ring,
    hold D E _ _ (fixed D du i j) (fixed E eu i j),
    d_both W.hs hk.le hl D E ds es,
    pair_deriv W.hu (by omega : 2*p ≤ 6) (by omega : 2*q+1 < 6) A B au bu,
    ← CharTwo.add_sq]
  unfold wt
  congr 1
  ring
end
end Harborth.SixColumn
