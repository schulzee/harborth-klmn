import TwoEven47Pool
import TwoEven47Product
import TwoEven47Total
import Even47Isotropic

namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Polynomial Harborth.EvenStage.Positive.Filtration
open Harborth.BasePaper.Pencil (starC)
open Harborth.Upper (Separate)
open scoped Classical
noncomputable section
variable {a d n : ℕ} (B : Table a d n) (y : Fin n → K a d)
abbrev Places (a d n : ℕ) := Fin n × A a × A d × T a d

def marks := univ.filter fun z : Places a d n =>
  z.2.2.2 ≠ .inl z.2.1 ∧ z.2.2.2 ≠ .inr z.2.2.1 ∧
    B.bit (.inl (z.2.1,z.2.2.1)) (starC z.1 z.2.2.2) = 1

theorem sep (p : A a) (q : A d) (c : Fin n) (r : T a d) :
    Separate (.inl (p,q)) (starC c r) ↔ r ≠ .inl p ∧ r ≠ .inr q := by
  cases r <;> simp [Separate,starC,Upper.ends,ne_comm]

theorem marks_card : ((marks B).card:ℤ) = mix B (index a d) := by
  simp only [marks,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Fintype.sum_prod_type,mix,hit,edge,sep,and_assoc]
  conv_rhs =>
    enter [2,p,2,q]
    rw [sum_comm]
  conv_rhs =>
    enter [2,p]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← (index a d).sum_comp]

abbrev Polys (a d : ℕ) := Box a d 0 → (K a d)[X]
def samples : Polys a d →ₗ[K a d] (↥(marks B) → K a d) where
  toFun f z := value (ev (y z.val.1) f) z.val.2.1 z.val.2.2.1 (lam z.val.2.2.2)
  map_add' f g := by
    funext z
    simp only [map_add,value,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c f := by
    funext z
    simp only [map_smul,value,Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply,← mul_assoc]

theorem ker_samples (f : Polys a d) :
    f ∈ LinearMap.ker (samples B y) ↔ ∀ c, ev (y c) f ∈ supported (grid c B) 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro h c p q r hp hq he
    exact h ⟨(c,p,q,r),mem_filter.mpr ⟨mem_univ _,hp,hq,he⟩⟩
  · rintro h ⟨⟨c,p,q,r⟩,hz⟩
    obtain ⟨hp,hq,he⟩ := (mem_filter.mp hz).2
    exact h c p q r hp hq he

def scale (z : Places a d n) :=
  weight y z.1 * weight (s (d:=d)) z.2.1 * weight (u (a:=a)) z.2.2.1 * weight lam z.2.2.2

theorem scale_ne (hy : Function.Injective y) (z : Places a d n) : scale y z ≠ 0 := by
  have hx : Function.Injective (s (a:=a) (d:=d)) :=
    node_injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  have hu : Function.Injective (u (a:=a) (d:=d)) :=
    node_injective.comp (Sum.inl_injective.comp Sum.inr_injective)
  have hl : Function.Injective (lam (a:=a) (d:=d)) := node_injective.comp Sum.inr_injective
  simp [scale,Ordered.weight_nonzero hy,Ordered.weight_nonzero hx,Ordered.weight_nonzero hu,
    Ordered.weight_nonzero hl]

#print axioms marks_card
#print axioms ker_samples
#print axioms scale_ne
end
end Harborth.TwoEven47
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Polynomial Harborth.EvenStage.Positive.Filtration Module
open Harborth.BasePaper.Pencil (starC)
open scoped Classical
noncomputable section
variable {a d n t : ℕ} (B : Table a d n) (y : Fin n → K a d)

def sample (f : Polys a d) (z : Places a d n) :=
  value (ev (y z.1) f) z.2.1 z.2.2.1 (lam z.2.2.2)

theorem sample_ortho (hy : Function.Injective y) (b : Fin n)
    (f : Polys a d) (hf : f ∈ PoolA y t) (g : Polys a d) (hg : g ∈ PoolB y (n-t)) :
    ∑ z : ↥(marks B), scale y z.val * samples B y f z * samples B y g z = 0 := by
  have h := form_zero B b hy (mem_space.mp hf).1 (mem_space.mp hg).1
  let v (z : Places a d n) := scale y z * sample y f z * sample y g z
  suffices H : ∑ z ∈ marks B, v z = 0 by
    rw [← sum_attach] at H
    exact H
  rw [marks,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Eq.trans ?_ h
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => ?_
  simp only [v,scale,sample,term,grid,embed,Sum.elim_inl,Sum.elim_inr]
  by_cases e : r = .inl p
  · subst r
    simp [vanA ((mem_space.mp hf).2 c) p q]
  by_cases w : r = .inr q
  · subst r
    simp [vanB ((mem_space.mp hg).2 c) p q]
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with k|k
  · simp [k]
  simp only [e,w,k,ne_eq,not_false_eq_true,true_and,if_true,map_one]
  ring

theorem kernels (t : ℕ) :
    PoolA y t ⊓ LinearMap.ker (samples B y) = space y (localA B 0) t ∧
    PoolB y t ⊓ LinearMap.ker (samples B y) = space y (localB B 0) t := by
  constructor <;> apply Submodule.ext <;> intro f <;>
    simp only [PoolA,PoolB,Submodule.mem_inf,mem_space,ker_samples,localA,localB,forall_and] <;>
    tauto

theorem mixed_count (hy : Function.Injective y) (b : Fin n) (ht : t ≤ n) :
    tau a d n ≤ mix B (index a d) + (dimA B y 0 t + dimB B y 0 (n-t)) := by
  have h := bound_pair (fun z : ↥(marks B) => scale y z.val)
    (PoolA y t) (PoolB y (n-t)) (fun i => scale_ne y hy i.val)
    (samples B y) (sample_ortho B y hy b)
  rw [Fintype.card_coe,(kernels B y t).1,(kernels B y (n-t)).2] at h
  have eq := marks_card B
  unfold dimA dimB D
  have lo := pool_dim hy ht
  omega

#print axioms sample_ortho
#print axioms mixed_count
end
end Harborth.TwoEven47
