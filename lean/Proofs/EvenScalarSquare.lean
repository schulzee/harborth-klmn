import EvenScalarDeriv
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} (G : Grid K (2*a) (2*d))

def Independent := ∀ (v : Fin (2*a) → K) (w : Fin (2*d) → K),
    ∃ D : Derivation ℤ K K, (∀ i, D (G.s i) = v i) ∧ (∀ i, D (G.u i) = w i)

abbrev Base (a d : ℕ) := GenField (2*a+2*d) (ZMod 2)

def generic (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) : Grid (Base a d) (2*a) (2*d) where
  s i := genNodes (2*a+2*d) (ZMod 2) (finSumFinEquiv (.inl i))
  u i := genNodes (2*a+2*d) (ZMod 2) (finSumFinEquiv (.inr i))
  hs := (genNodes_injective _ _).comp (finSumFinEquiv.injective.comp Sum.inl_injective)
  hu := (genNodes_injective _ _).comp (finSumFinEquiv.injective.comp Sum.inr_injective)
  row := by omega
  col := by omega

theorem generic_independent (ha : 1 ≤ a) (hd : 1 ≤ d) : (generic a d ha hd).Independent := by
  intro v w
  obtain ⟨D,h⟩ := generic_velocity (n := 2*a+2*d) (Sum.elim v w ∘ finSumFinEquiv.symm)
  refine ⟨D,fun i => ?_,fun i => ?_⟩
  · simpa only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using! h (finSumFinEquiv (.inl i))
  · simpa only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] using! h (finSumFinEquiv (.inr i))

variable (φ : Mask K (2*a) (2*d)) [CharP K 2]

def Binary := ∀ p q j, φ p q j ^ 2 = φ p q j

theorem derivative (bin : Binary φ) {k m l : ℕ} (hk : k ≤ a) (hm : m < d) (hl : l < a)
    (C D E : Derivation ℤ K K)
    (cx : ∀ i, C (G.s i) = 0) (cu : ∀ i, C (G.u i) = lagrangeWeight G.u i * G.u i ^ (2*m+1))
    (ev : ∀ i, D (G.s i) = lagrangeWeight G.s i * G.s i ^ (2*k))
    (od : ∀ i, E (G.s i) = lagrangeWeight G.s i * G.s i ^ (2*l+1))
    (p q : Fin (2*a)) (j : Fin (2*d)) (x : K) :
    E (D (C (G.wt p q j * φ p q j * ((G.s p + G.s q) * x^2)))) =
    (G.wt p q j * φ p q j * (x * (G.s p^k * G.s q^l + G.s p^l * G.s q^k) * G.u j^m))^2 := by
  have eq : G.wt p q j * φ p q j * ((G.s p + G.s q) * x^2) =
      lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q) *
        (lagrangeWeight G.u j * (φ p q j * x)^2) := by
    rw [mul_pow (φ p q j),bin]; unfold wt; ring
  have z : C (lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q)) = 0 := by
    rw [C.leibniz,map_add,cx,cx,C.leibniz,d_const G.hs C cx,d_const G.hs C cx]
    simp
  rw [eq,C.leibniz,z,smul_zero,add_zero,smul_eq_mul,d_odd G.hu (by omega) C cu,
    d_both G.hs (by omega) (by omega) D E ev od]
  unfold wt
  congr 1
  ring

def Square (P : Tri K) := G.H φ (fun x v y => (x+y) * P x v y ^ 2) = 0

theorem square_sym (ind : G.Independent) (bin : Binary φ) {P : Tri K} (h : G.Square φ P)
    {k m l : ℕ} (hk : k ≤ a) (hm : m < d) (hl : l < a) :
    G.mom φ P m k l = G.mom φ P m l k := by
  obtain ⟨C,cx,cu⟩ := ind (fun _ => 0) (fun i => lagrangeWeight G.u i * G.u i ^ (2*m+1))
  obtain ⟨D,ev,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*k)) (fun _ => 0)
  obtain ⟨E,od,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*l+1)) (fun _ => 0)
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← sq_eq_zero_iff]
  have hz := congrArg (fun v => E (D (C v))) (show G.H φ _ = 0 from h)
  simp only [H,map_sum,map_zero] at hz
  refine Eq.trans ?_ hz
  simp only [mom,H,← Finset.sum_add_distrib, CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [G.derivative φ bin hk hm hl C D E cx cu ev od]
  congr 1
  ring

#print axioms generic_independent
#print axioms square_sym
end
end Harborth.EvenScalar.Grid
