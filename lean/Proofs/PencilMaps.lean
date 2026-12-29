import PencilCrossings
import PencilRestriction

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Module
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c A B C : ℕ} (L : Nodes K l m n) (D : TripArc.Stars l m n)

def xp (a b c : ℕ) : (AltIndex (h a b c) → K) →ₗ[K] Vec K D.cr where
  toFun f i := atPair L a b c f (ep D i).1 (ep D i).2
  map_add' := by intros; funext; simp [atPair,pair_add]
  map_smul' := by intros; funext; simp [atPair,pair_smul]

def xq (A B C : ℕ) : (AltIndex (h A B C) → K) →ₗ[K] Dual K (Vec K D.cr) where
  toFun g := {
    toFun := fun x => ∑ i, μ L (ep D i).1 * μ L (ep D i).2 * x i * xp L D A B C g i
    map_add' := by intros; simp [mul_add,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; ring }
  map_add' := by
    intro f g; apply LinearMap.ext; intro x
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a f; apply LinearMap.ext; intro x
    simp only [map_smul,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,
      LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring

def common (e d : Edge l m n) :=
  if incident (ends e).1 d then (ends e).1 else (ends e).2

lemma shares {e d : Edge l m n} (h : ¬ Separate e d) :
    incident (common e d) e ∧ incident (common e d) d := by
  unfold common
  split
  · exact ⟨.inl rfl,by assumption⟩
  · rename_i h'
    refine ⟨.inr rfl,?_⟩
    unfold Separate at h
    unfold incident at *
    tauto

def localPart (a b c : ℕ) (x : Vec K (U a b c l m n)) (e d) :=
  if Separate e d then 0 else
    atStar L a b c x (common e d) e d * D.matrix K e d

lemma local_add (a b c : ℕ) (x y : Vec K (U a b c l m n)) (e d) :
    localPart L D a b c (x+y) e d = localPart L D a b c x e d + localPart L D a b c y e d := by
  have h (v : V l m n) : branch a b c (x+y) v = branch a b c x v + branch a b c y v := rfl
  unfold localPart
  split <;> simp [atStar,h,pair_add,add_mul]

lemma local_smul (a b c : ℕ) (u : K) (x : Vec K (U a b c l m n)) (e d) :
    localPart L D a b c (u • x) e d = u * localPart L D a b c x e d := by
  have h (v : V l m n) : branch a b c (u • x) v = u • branch a b c x v := rfl
  unfold localPart
  split <;> simp [atStar,h,pair_smul,mul_assoc]

def Ymap (a b c A B C : ℕ) :
    Tensor K (h A B C) →ₗ[K] Dual K (Vec K (U a b c l m n)) where
  toFun z := {
    toFun := fun x => ∑ e, ∑ d, μ L e * μ L d * localPart L D a b c x e d *
      pairing z (row L A B C d) (row L A B C e)
    map_add' := by intros; simp [local_add,mul_add,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intros; simp only [local_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
      ring }
  map_add' := by
    intro f g; apply LinearMap.ext; intro x
    simp [pair_add,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro u f; apply LinearMap.ext; intro x
    simp only [pair_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,
      LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
    ring

lemma xq_ker (A B C : ℕ) (g : AltIndex (h A B C) → K) [CharP K 2]
    (h : xq L D A B C g = 0) : xp L D A B C g = 0 := by
  funext i
  have h' := LinearMap.congr_fun h (Pi.single i 1)
  simp [xq,Pi.single_apply,ite_mul,mul_ite,μ_ne] at h'
  exact h'
#print axioms xq_ker
end
end Harborth.BasePaper.Pencil
