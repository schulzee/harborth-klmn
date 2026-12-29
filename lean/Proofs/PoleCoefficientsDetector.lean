import PoleCoefficientsAll
import EvenStageDetector
import EvenStageEndpoint
/-! Column detection for the odd pole, (13) to (15) of nodes_v2. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
    (D : Data K (2*a+1) (2*d))
    (T : Fin (2*d) → Tournament (Fin (2*a+1)))
    (Q : Fin (2*d) → BivPoly K (a-1) (a-1)) (W : Func K)

def common : RowArray K (2*d) (2*a+1) := fun i p q =>
  tourEntry (K:=K) ((T i).adj p q) * (D.x p - D.x q) * evalBiv (Q i) (D.x p) (D.x q)

def lifted : EdgeArray K (2*d) (2*a+1) := fun i j p q =>
  D.lift p i q j * W (D.u i) (D.x p) (D.u j) (D.x q)

omit [CharP K 2] in
lemma raw_Z (k l t : ℕ) :
    rawZ D.u D.x (common D T Q) k l t =
      Z T D.u D.x (fun i => evalBiv (Q i)) k l t := by
  simp only [rawZ,Z,response,common,powerWeight,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma raw_F (p q k l : ℕ) :
    raw D p q k l W =
    rawF D.u D.x (lifted D W) (k+1) l p q + rawF D.u D.x (lifted D W) k (l+1) p q := by
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply',Data.quad,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.mul_apply,mono,rawF,lifted,powerWeight,lagWt_eq_lagrangeWeight,
    ← Finset.sum_add_distrib]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm_cycle]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [CharTwo.sub_eq_add]
  ring

def Square :=
  rawS D.u D.x (common D T Q) = initialSquare D.u D.x (lifted D W)

def Axes :=
  ∀ p q k l : ℕ, Nonempty (Axis D.u D.x p q × Axis D.x D.u k l)

theorem column_tests (axes : Axes D) (sq : Square D T Q W) (test : Tests D W a)
    (k l : ℕ) (hk : k < a) (hl : l < a) (i : Fin (2*d)) :
    response (T i) D.x (evalBiv (Q i)) k l = 0 := by
  apply separate_rows T D.u D.hu D.x (fun i => evalBiv (Q i)) k l _ i
  intro q hq p hp
  obtain ⟨⟨A,B⟩⟩ := axes p q k l
  rw [add_comm q p,← raw_Z,initial_derivatives A B D.hu D.hx
    (by omega) (by omega) (by omega) (by omega) _ _ sq]
  have h : rawF D.u D.x (lifted D W) k l p q = rawF D.u D.x (lifted D W) l k p q := by
    apply shift_symmetry (H:=fun r s => rawF D.u D.x (lifted D W) r s p q)
      (d:=a-1) _ (by omega) (by omega)
    intro r hr s hs
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add,← raw_F]
    exact test p q r s hp (by omega) (by omega) (by omega)
  rw [h,CharTwo.add_self_eq_zero]

theorem detector (ha : 1 ≤ a) (φ : GenField (2*a+1) (ZMod 2) →+* K)
    (hx : D.x = φ ∘ genNodes (2*a+1) (ZMod 2))
    (axes : Axes D) (sq : Square D T Q W) (test : Tests D W a) :
    Q = 0 ∧ ∀ p ≤ d, ∀ q < d, raw D p q (a-1) (a-1) W = 0 := by
  have z : Q = 0 := by
    funext i
    have det := balanced_detector (n:=2*a+1) (a:=a-1) (b:=a-1) (by omega)
      (by omega) (by omega) (T i)
    apply (rowTest_iff _ _).mp (extend_detector φ (T i) _ det.1) (Q i)
    apply row_zero_of_response
    intro k hk l hl
    rw [← hx]
    exact column_tests D T Q W axes sq test k l (by omega) (by omega) i
  refine ⟨z,?_⟩
  intro p hp q hq
  obtain ⟨⟨A,B⟩⟩ := axes p q a (a-1)
  rw [raw_F,Nat.sub_add_cancel ha,← initial_derivatives A B D.hu D.hx
    (by omega) (by omega) (by omega) (by omega) _ _ sq,z]
  simp [rawZ,common,evalBiv]

#print axioms detector
end
end Harborth.PoleCoefficients
