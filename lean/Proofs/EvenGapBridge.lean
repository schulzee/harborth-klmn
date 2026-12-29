import EvenStageTable

/-! Card 202, Lemma 4. Separate the fixed, translation-invariant edge
coefficient from the four test powers. This identifies the original
coefficient keys and the gap tests on an arbitrary translated function. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} (D : Data K (2*a) (2*d))
  (b : Fin (2*a)) (c : Fin (2*d))

abbrev Ix (a d : ℕ) := Fin (2*a) × Fin (2*d) × Fin (2*a) × Fin (2*d)

def ku (i : Ix a d) :=
  lagrangeWeight D.x i.1 * lagrangeWeight D.u i.2.1 *
    lagrangeWeight D.x i.2.2.1 * lagrangeWeight D.u i.2.2.2 *
    (D.x i.1 - D.x i.2.2.1) * (D.u i.2.1 - D.u i.2.2.2) *
    lift D.matrix (root b c) i.1 i.2.1 i.2.2.1 i.2.2.2

def keySum (W : Func K) (r t k l : ℕ) :=
  ∑ i : Ix a d, ku D b c i * (D.u i.2.1)^r * (D.u i.2.2.2)^t *
    (D.x i.1)^k * (D.x i.2.2.1)^l * W (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1)

lemma keySum_orig (J : Coeff K a d 1) (r t k l : ℕ) :
    keySum D b c (EvenStage.eval J) r t k l = (D.along (root b c)).key J r t k l := by
  simp only [keySum,Ix,Fintype.sum_prod_type,ku,Data.key,moment,Data.strip,
    Data.along,Data.replaceLift,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

lemma keySum_gap [CharP K 2] (W : Func K) (r t k l : ℕ) :
    keySum D b c W r t k l =
      gap (Ftest D b c W) k l (r+1) t + gap (Ftest D b c W) k l r (t+1) := by
  simp only [keySum,Ix,Fintype.sum_prod_type,ku,Ftest,gap,tests,rawF,lifted,Pmask,Vmask,
    powerWeight,lift_root,lagWt_eq_lagrangeWeight,← Finset.sum_add_distrib,char2_sub_eq_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

lemma ku_shift (E : Type) [Field E] (φ ψ : K →+* E) (x y : E)
    (hx : ∀ i, φ (D.x i) = ψ (D.x i) + x) (hu : ∀ i, φ (D.u i) = ψ (D.u i) + y)
    (i : Ix a d) : φ (ku D b c i) = ψ (ku D b c i) := by
  have m (p j q k) : φ (D.matrix p j q k) = ψ (D.matrix p j q k) := by
    unfold Data.matrix; split <;> simp
  simp only [ku,lift_root,lagrangeWeight,map_mul,map_add,map_sub,map_inv₀,map_prod,
    hx,hu,m,add_sub_add_right_eq_sub]

lemma initial_original [CharP K 2] (J : Coeff K a d 1) :
    InitialKeys a d (Ftest D b c (EvenStage.eval J)) ↔ (D.along (root b c)).Keys 0 J := by
  simp only [InitialKeys,Data.Keys,Nat.add_zero,←keySum_gap,keySum_orig]

#print axioms keySum_orig
#print axioms keySum_gap
#print axioms ku_shift
#print axioms initial_original
end
end Harborth.EvenStage.OrderOne
