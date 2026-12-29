import EvenScalarExtension
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} (G : Grid K (2*a) (2*d))
variable (φ : Mask K (2*a) (2*d)) [CharP K 2]
theorem even_single {n m : ℕ} {w : Fin n → K} (hw : Function.Injective w) (hm : 2*m ≤ n)
    (C : Derivation ℤ K K) (cu : ∀ i, C (w i) = lagrangeWeight w i * w i ^ (2*m))
    (j : Fin n) (x : K) :
    C (lagrangeWeight w j * w j * x^2) +
    (if 2*m=n then 1 else 0 : K) * (lagrangeWeight w j * w j * x^2) =
    (lagrangeWeight w j * w j^m * x)^2 := by
  rw [C.leibniz,d_sq,C.leibniz,cu,d_weight hw hm C cu,Nat.cast_mul,
    CharP.cast_eq_zero K 2,zero_mul,zero_mul,zero_mul,zero_add]
  simp only [smul_eq_mul,mul_zero,zero_add,mul_add]
  rw [mul_comm 2 m,pow_mul,add_assoc]
  have pair (u : K) : x^2 * (w j * (u * lagrangeWeight w j)) + u * (lagrangeWeight w j * w j * x^2) = 0 := by
    rw [show x^2 * (w j * (u * lagrangeWeight w j)) = u * (lagrangeWeight w j * w j * x^2) by ring,CharTwo.add_self_eq_zero]
  rw [pair,add_zero]
  ring

theorem odd_derivative (bin : Binary φ) {k m l : ℕ} (hk : k ≤ a) (hm : m ≤ d) (hl : l < a)
    (C D E : Derivation ℤ K K)
    (cx : ∀ i, C (G.s i) = 0) (cu : ∀ i, C (G.u i) = lagrangeWeight G.u i * G.u i ^ (2*m))
    (ev : ∀ i, D (G.s i) = lagrangeWeight G.s i * G.s i ^ (2*k))
    (od : ∀ i, E (G.s i) = lagrangeWeight G.s i * G.s i ^ (2*l+1))
    (p q : Fin (2*a)) (j : Fin (2*d)) (x : K) :
    let A := G.wt p q j * φ p q j * ((G.s p + G.s q) * x^2 * G.u j)
    E (D (C A + (if 2*m=2*d then 1 else 0 : K) * A)) =
    (G.wt p q j * φ p q j * (x * (G.s p^k * G.s q^l + G.s p^l * G.s q^k) * G.u j^m))^2 := by
  dsimp only
  have eq : G.wt p q j * φ p q j * ((G.s p + G.s q) * x^2 * G.u j) =
      lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q) *
        (lagrangeWeight G.u j * G.u j * (φ p q j * x)^2) := by
    rw [mul_pow (φ p q j),bin]; unfold wt; ring
  have z : C (lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q)) = 0 := by
    rw [C.leibniz,map_add,cx,cx,C.leibniz,d_const G.hs C cx,d_const G.hs C cx]
    simp
  rw [eq,C.leibniz,z,smul_zero,add_zero,smul_eq_mul,
    mul_left_comm (if 2*m=2*d then 1 else 0 : K),← mul_add,even_single G.hu (by omega) C cu,
    d_both G.hs (by omega) (by omega) D E ev od]
  unfold wt
  congr 1
  ring

def OddSquare (P : Tri K) := G.H φ (fun x v y => (x+y) * P x v y ^ 2 * v) = 0

theorem odd_sym (ind : G.Independent) (bin : Binary φ) {P : Tri K} (h : G.OddSquare φ P)
    {k m l : ℕ} (hk : k ≤ a) (hm : m ≤ d) (hl : l < a) :
    G.mom φ P m k l = G.mom φ P m l k := by
  obtain ⟨C,cx,cu⟩ := ind (fun _ => 0) (fun i => lagrangeWeight G.u i * G.u i ^ (2*m))
  obtain ⟨D,ev,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*k)) (fun _ => 0)
  obtain ⟨E,od,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*l+1)) (fun _ => 0)
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← sq_eq_zero_iff]
  have hz := congrArg (fun v => E (D (C v + (if 2*m=2*d then 1 else 0 : K) * v))) (show G.H φ _ = 0 from h)
  simp only [H,map_sum,map_zero,mul_zero,add_zero,Finset.mul_sum,← Finset.sum_add_distrib] at hz
  refine Eq.trans ?_ hz
  simp only [mom,H,← Finset.sum_add_distrib, CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [G.odd_derivative φ bin hk hm hl C D E cx cu ev od]
  congr 1
  ring

#print axioms odd_sym
end
end Harborth.EvenScalar.Grid
