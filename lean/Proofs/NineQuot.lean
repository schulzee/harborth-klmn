import NineRoot
import NineMatchGauge
import EightAgreementMoments
namespace Harborth.EvenStage.Nine
open Finset Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {q δ : ℕ} {u : Ix → K} {O : Finset Ix}
set_option maxHeartbeats 1200000

abbrev Position := Ix × Ix × Ix
abbrev Out := Fin 2 × Position
def diff (A B : Mask) : Mask := fun i j => A i j ^^ B i j

def project (u : Ix → K) (O : Finset Ix) : (Ix → K) →ₗ[K] (Position → K) where
  toFun w t := if t.1 ∉ O ∧ t.2.1 ∉ O ∧ t.2.2 ∉ O then
      (u t.1-u t.2.1) * w t.2.2 + (u t.2.1-u t.2.2)*w t.1 + (u t.2.2-u t.1)*w t.2.1
    else 0
  map_add' a b := by funext t; simp only [Pi.add_apply]; split <;> ring
  map_smul' c a := by
    funext t; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; split <;> ring

lemma project_iff (hu : Function.Injective u) (ho : O.card ≤ 1) (w : Ix → K) :
    project u O w = 0 ↔ ∃ a b, ∀ i, i ∉ O → w i = a + u i*b := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Matching.fresh (T:=O) (by omega)
    obtain ⟨j,hj,ij,_,_⟩ := Matching.fresh3 (by omega : O.card ≤ 4) i i i
    have n := sub_ne_zero.mpr (hu.ne ij)
    refine ⟨(u i*w j-u j*w i)/(u i-u j),(w i-w j)/(u i-u j),?_⟩
    intro k hk
    have e := congrFun h (i,j,k)
    simp only [project,LinearMap.coe_mk,AddHom.coe_mk,hi,hj,hk,not_false_eq_true,true_and,if_true,Pi.zero_apply] at e
    field_simp
    linear_combination e
  · rintro ⟨a,b,e⟩
    funext t
    simp only [project,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
    split
    · next h => rw [e _ h.1,e _ h.2.1,e _ h.2.2]; ring
    · rfl

def obs (u : Ix → K) (M : Mask) (O : Finset Ix) (δ q : ℕ) :
    (Fin q → K) →ₗ[K] (Out → K) where
  toFun Q t := project u O (raw u M δ Q t.1) t.2
  map_add' A B := by
    funext t
    have eq : raw u M δ (A+B) t.1 = raw u M δ A t.1 + raw u M δ B t.1 := by
      funext j
      simp only [raw,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    simp only [eq,map_add,Pi.add_apply]
  map_smul' c A := by
    funext t
    have eq : raw u M δ (c • A) t.1 = c • raw u M δ A t.1 := by
      funext j
      simp only [raw,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [eq,map_smul,RingHom.id_apply,Pi.smul_apply]

lemma obs_apply (M : Mask) (Q : Fin q → K) (t : Out) :
    obs u M O δ q Q t = project u O (raw u M δ Q t.1) t.2 := rfl

lemma obs_zero (hu : Function.Injective u) (ho : O.card ≤ 1) (M : Mask) (Q : Fin q → K) :
    obs u M O δ q Q = 0 ↔ Kernel u M O δ Q := by
  constructor
  · intro e r
    exact (project_iff hu ho _).mp (funext fun t => congrFun e (r,t))
  · intro h
    funext t
    exact congrFun ((project_iff hu ho _).mpr (h t.1)) t.2

lemma obs_diff [CharP K 2] (A B : Mask) (Q : Fin q → K) :
    obs u (diff A B) O δ q Q = obs u A O δ q Q + obs u B O δ q Q := by
  funext t
  have e : raw u (diff A B) δ Q t.1 = raw u A δ Q t.1 + raw u B δ Q t.1 := by
    funext j
    simp only [raw,diff,Eight.xor_nat,mul_add,sum_add_distrib,Pi.add_apply]
  simp only [obs_apply,e,map_add,Pi.add_apply]


lemma obs_mem (F : Subfield K) (hu : ∀ i, u i ∈ F) (M : Mask)
    (Q : Fin q → K) (hq : ∀ i, Q i ∈ F) (t : Out) : obs u M O δ q Q t ∈ F := by
  have lw (j) : lagrangeWeight u j ∈ F := by
    rw [lagrangeWeight]
    exact F.inv_mem (F.prod_mem fun i _ => F.sub_mem (hu _) (hu _))
  have hr (i j) : raw u M δ Q i j ∈ F := by
    apply F.sum_mem; intro l _
    exact F.mul_mem (F.mul_mem (F.mul_mem (F.mul_mem (lw l) (F.pow_mem (hu _) _))
      (F.add_mem (hu _) (hu _))) (F.sum_mem fun k _ => F.mul_mem (hq k) (F.pow_mem (hu _) _)))
      (by cases M l j <;> simp)
  simp only [obs_apply,project,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · exact F.add_mem (F.add_mem (F.mul_mem (F.sub_mem (hu _) (hu _)) (hr _ _))
      (F.mul_mem (F.sub_mem (hu _) (hu _)) (hr _ _)))
      (F.mul_mem (F.sub_mem (hu _) (hu _)) (hr _ _))
  · exact F.zero_mem

#print axioms obs_zero
end
end Harborth.EvenStage.Nine
