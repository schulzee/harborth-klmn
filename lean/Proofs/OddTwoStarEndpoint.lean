import PoleCoefficientsExtension
/-! The column derivative with exponent 2d. The original vanishing
sum cancels the endpoint term in the derivative of a Lagrange weight. -/
namespace Harborth.EvenScalar.Grid.Odd
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} (G : Grid K (2*a+1) (2*d))
variable (φ : Mask K (2*a+1) (2*d)) [CharP K 2]

def EdgeSquare (P : Tri K) := G.H φ (fun x v y => (x+y) * v * P x v y ^ 2) = 0

theorem edge_diff (bin : Binary φ) (C : Derivation ℤ K K)
    (cx : ∀ i, C (G.s i) = 0)
    (cu : ∀ i, C (G.u i) = lagrangeWeight G.u i * G.u i ^ (2*d))
    (p q : Fin (2*a+1)) (j : Fin (2*d)) (x : K) :
    C (G.wt p q j * φ p q j * ((G.s p + G.s q) * G.u j * x^2)) =
    G.wt p q j * φ p q j * ((G.s p + G.s q) * G.u j * x^2) +
    lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q) *
      (lagrangeWeight G.u j * G.u j^d * (φ p q j*x))^2 := by
  have eq : G.wt p q j * φ p q j * ((G.s p + G.s q) * G.u j * x^2) =
      lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q) *
        (lagrangeWeight G.u j * G.u j * (φ p q j * x)^2) := by
    rw [mul_pow (φ p q j),bin]; unfold wt; ring
  have z : C (lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q)) = 0 := by
    rw [C.leibniz,map_add,cx,cx,C.leibniz,d_const G.hs C cx,d_const G.hs C cx]
    simp
  have e : C (lagrangeWeight G.u j) = lagrangeWeight G.u j := by
    rw [d_weight G.hu le_rfl C cu,Nat.cast_mul,CharP.cast_eq_zero K 2,
      if_pos rfl,zero_mul,zero_mul,zero_mul,zero_add,one_mul]
  rw [eq,C.leibniz,z,smul_zero,add_zero,smul_eq_mul,C.leibniz,d_sq,smul_zero,
    zero_add,smul_eq_mul,C.leibniz,cu,e]
  simp only [smul_eq_mul]
  ring

theorem edge_sym (ind : Independent G) (bin : Binary φ) {P : Tri K} (h : EdgeSquare G φ P)
    {k l : ℕ} (hk : k ≤ a) (hl : l < a) :
    mom G φ P d k l = mom G φ P d l k := by
  obtain ⟨C,cx,cu⟩ := ind (fun _ => 0) (fun i => lagrangeWeight G.u i * G.u i ^ (2*d))
  obtain ⟨D,ev,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*k)) (fun _ => 0)
  obtain ⟨E,od,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*l+1)) (fun _ => 0)
  unfold EdgeSquare H at h
  have hz := congrArg C h
  simp only [map_sum,map_zero,edge_diff G φ bin C cx cu,Finset.sum_add_distrib] at hz
  rw [h,zero_add] at hz
  have z := congrArg (fun t => E (D t)) hz
  simp only [map_sum,map_zero] at z
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← sq_eq_zero_iff]
  refine Eq.trans ?_ z
  simp only [mom,H,← Finset.sum_add_distrib, CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [d_both G.hs (by omega : 2*k ≤ 2*a+1) (by omega : 2*l+1 < 2*a+1) D E ev od]
  unfold wt; congr 1; ring
theorem edge_shift_sym (ind : Independent G) (bin : Binary φ)
    {P : Tri K} {b h : ℕ} (z : EdgeSquare G φ (times P b h))
    {k l : ℕ} (hk : k ≤ a) (hl : l ≤ a) :
    mom G φ P (d+b) k (l+h) = mom G φ P (d+b) l (k+h) := by
  have aux (r s : ℕ) : mom G φ P (d+b) r (s+h) = mom G φ (times P b h) d r s := by
    unfold mom times; congr 1; funext x v y; ring
  rw [aux,aux]
  rcases lt_or_eq_of_le hl with t|t
  · exact edge_sym G φ ind bin z hk t
  rcases lt_or_eq_of_le hk with e|e
  · exact (edge_sym G φ ind bin z hl e).symm
  rw [t,e]

theorem edge_bracket (ind : Independent G) (bin : Binary φ)
    {P : Tri K} {b h : ℕ} (z : EdgeSquare G φ (times P b h))
    (z' : EdgeSquare G φ (times P b (h+1)))
    {k l : ℕ} (hk : k < a) (hl : l ≤ a) :
    bracket G φ P k (d+b) (l+h) = 0 := by
  have h1 := edge_shift_sym G φ ind bin z (k:=k+1) hk hl
  have h2 := edge_shift_sym G φ ind bin z' hk.le hl
  rw [show k+1+h = k+(h+1) by omega, ← h2] at h1
  suffices bracket G φ P k (d+b) (l+h) =
      mom G φ P (d+b) (k+1) (l+h) + mom G φ P (d+b) k (l+(h+1)) by
    rw [this,h1,CharTwo.add_self_eq_zero]
  simp only [bracket,mom,H,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring


#print axioms edge_bracket
end
end Harborth.EvenScalar.Grid.Odd
