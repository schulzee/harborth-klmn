import SplitAllPieces
import PoleCoefficientsExtension

/-! #129 §6. For E₂ use the full horizontal moment strip, including
all higher powers. Each nonzero term pays for the multiplier v. -/
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.EvenScalar.Grid Harborth.EvenScalar.Grid.Odd
open OrderOne.Shift BundleAll Finset
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}
variable (D : Data K (2*a+1) (2*d)) (A : Array4 K m n)

def powerU (k : ℕ) := ∑ i, lagrangeWeight D.u i * D.u i^k

lemma powerU_zero {k : ℕ} (hk : k+1 < 2*d) : powerU D k = 0 := by
  rw [powerU,PoleCoefficients.power_sum D.hu _ (by omega),if_neg (by omega)]

lemma e2_expand (f : ℕ) :
    momentStrip D.transpose A f =
      ∑ i, ∑ j, ∑ k, ∑ l,
      ((A i j k l * powerU D (f+i.val+1)) •
        (fun s v y => s^k.val*v^j.val*y^l.val : Harborth.EvenScalar.Tri K) +
       (A i j k l * powerU D (f+i.val)) •
        (fun s v y => s^k.val*v^(j.val+1)*y^l.val : Harborth.EvenScalar.Tri K)) := by
  funext s v y
  simp only [momentStrip,Data.transpose,OrderOne.Shift.val,Finset.sum_apply,powerU,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,mul_sum,sum_mul,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun p _ => by
    simp only [pow_add];ring

lemma e2_box (cap : SumCaps a d L (switch A))
    (low : ∀ i j k l, A i j k l ≠ 0 → k.val ≤ a+1 ∧ (d+2 ≤ i.val → k.val+i.val+1 ≤ a+d))
    (f c : ℕ) (eq : f+c+1=d) (hc : 3 ≤ c) :
    momentStrip D.transpose A f ∈ StripBox K a d c := by
  rw [e2_expand]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
  by_cases z : A i j k l = 0
  · simp [z]
  have e := cap k l i j z
  have := low i j k l z
  unfold caps at e
  apply Submodule.add_mem
  · by_cases h : f+i.val+1+1 < 2*d
    · simp [powerU_zero D h]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_,_,_,by omega,by omega,by omega,rfl⟩
  by_cases h : f+i.val+1 < 2*d
  · simp [powerU_zero D h]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨_,_,_,by omega,by omega,by omega,rfl⟩

lemma piece_eq (G : Harborth.EvenScalar.Grid K (2*a+1) (2*d)) (hs : G.s = D.x) (hu : G.u = D.u)
    (T : Fin (2*d) → Fin (2*a+1) → Fin (2*a+1) → K) (f g k l : ℕ) :
    piece D.transpose T A f g k l =
      bracket G (fun p q j => T j p q) (momentStrip D.transpose A f) k g l := by
  simp only [piece,localTest,tested,Odd.bracket,H,wt,hs,hu,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    simp only [Data.transpose];ring

#print axioms e2_box
#print axioms piece_eq
end
end Harborth.EvenStage.Cluster
