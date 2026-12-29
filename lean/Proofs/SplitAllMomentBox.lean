import SplitAllFinish
import BundleAllE2
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.PoleCoefficients OrderOne.Shift BundleAll Finset
open Harborth.EvenScalar (Tri Grid Mask)
noncomputable section
variable {K : Type} [Field K] {m n N M a b c t : ℕ}
set_option maxHeartbeats 1800000

def RectSpace (K : Type) [Field K] (a b c : ℕ) : Submodule K (Harborth.EvenScalar.Tri K) :=
  Submodule.span K {W | ∃ e g h : ℕ, e ≤ a ∧ g ≤ b ∧ h ≤ c ∧
    W = fun s v y => s^e * v^g * y^h}

def up (K : Type) [Field K] (t : ℕ) : Harborth.EvenScalar.Tri K →ₗ[K] Harborth.EvenScalar.Tri K where
  toFun P x y z := x^t * P x y z
  map_add' := by intros;funext x y z;simp [mul_add]
  map_smul' := by intros;funext x y z;simp;ring

lemma term {i j k : ℕ} (hi : t ≤ i) (ha : i ≤ a+t) (hb : j ≤ b) (hc : k ≤ c) :
    (fun x y z => x^i*y^j*z^k : Harborth.EvenScalar.Tri K) ∈ (RectSpace K a b c).map (up K t) := by
  refine ⟨fun x y z => x^(i-t)*y^j*z^k,Submodule.subset_span ⟨_,_,_,by omega,hb,hc,rfl⟩,?_⟩
  funext x y z
  simp only [up,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hi]

variable (D : Data K N M) (A : Array4 K m n)
def powWt (k : ℕ) := ∑ i, lagrangeWeight D.x i * D.x i^k

lemma powWt_zero {k : ℕ} (hk : k+1 < N) : powWt D k = 0 := by
  rw [powWt,PoleCoefficients.power_sum D.hx _ (by omega),if_neg (by omega)]

lemma mom_expand (f : ℕ) :
    momentStrip D A f =
      ∑ i, ∑ j, ∑ k, ∑ l,
      ((A i j k l * powWt D (f+i.val+1)) •
        (fun s v y => s^k.val*v^j.val*y^l.val : Harborth.EvenScalar.Tri K) +
       (A i j k l * powWt D (f+i.val)) •
        (fun s v y => s^k.val*v^(j.val+1)*y^l.val : Harborth.EvenScalar.Tri K)) := by
  funext s v y
  simp only [momentStrip,OrderOne.Shift.val,Finset.sum_apply,powWt,Pi.smul_apply,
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

lemma mom_cap (f : ℕ) (cap : ∀ i j k l, A i j k l ≠ 0 → N ≤ f+i.val+2 →
    t ≤ k.val ∧ k.val ≤ a+t ∧ j.val ≤ b ∧ (N ≤ f+i.val+1 → j.val+1 ≤ b) ∧ l.val ≤ c) :
    ∃ P ∈ RectSpace K a b c, up K t P = momentStrip D A f := by
  change momentStrip D A f ∈ (RectSpace K a b c).map (up K t)
  rw [mom_expand]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
  by_cases z : A i j k l = 0
  · simp [z]
  apply Submodule.add_mem
  · by_cases h : f+i.val+1+1 < N
    · simp [powWt_zero D h]
    have := cap i j k l z (by omega)
    apply Submodule.smul_mem
    exact term (by omega) (by omega) (by omega) (by omega)
  by_cases h : f+i.val+1 < N
  · simp [powWt_zero D h]
  have := cap i j k l z (by omega)
  apply Submodule.smul_mem
  exact term (by omega) (by omega) (by omega) (by omega)

#print axioms mom_cap
end
end Harborth.EvenStage.Cluster
