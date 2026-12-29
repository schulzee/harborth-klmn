import ThreeOdd47Diff
namespace Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Harborth.Even47 (A weight)
open Harborth.TwoEven47 (recover)
open Finset Polynomial Harborth.EvenStage.Positive.Filtration Module
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

theorem p_to_q (r : A (a+d+1)) :
    LinearMap.ker (P (block B) labels w b t r).mulVecLin ≤
      LinearMap.ker (Q (block B) labels w b t r).mulVecLin := by
  intro v h
  rw [mem_Q]
  intro i
  have z := ((mem_P _ _ _ _ _ _).mp h).2
  rw [z,z,mul_zero]

theorem qA (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t) :
    LA B b w t f ∈ Qtarget B b w t := by
  refine mem_space.mpr ⟨lift_width true (by omega) f _,fun r => ?_⟩
  cases hr : ix a d r with
  | inl p => exact p_to_q B b w r (pA B b w hj ha hd hk hy ht hf r p hr)
  | inr q =>
    rw [mem_Q]
    intro i
    rw [LA,diff_eval B b w true (mem_space.mp hf).1,diff_eval B b w true (mem_space.mp hf).1,
      labels,nodes,hr]
    exact backQ_B B b w hy hf i q

theorem qB (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n)
    {f : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space w (localB (RingHom.id _) B j) t) :
    LB B b w t f ∈ Qtarget B b w t := by
  refine mem_space.mpr ⟨lift_width false (by omega) f _,fun r => ?_⟩
  cases hr : ix a d r with
  | inr q => exact p_to_q B b w r (pB B b w hj ha hd hk hy ht hf r q hr)
  | inl p =>
    rw [mem_Q]
    intro i
    rw [LB,diff_eval B b w false (mem_space.mp hf).1,diff_eval B b w false (mem_space.mp hf).1,
      labels,nodes,hr]
    exact backQ_A B b w hy hf i p

section
variable {v : ℕ} (B : B1 a d (2*v+1)) (b : O v) (w : O v → K a d)
theorem sup_Q (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ 2*v+1) :
    imageA (RingHom.id _) B w j t ⊔ imageB (RingHom.id _) B w j t ≤ (Qtarget B b w t).map (read w j) := by
  apply sup_le
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,qA B b w hj ha hd hk hy ht f.property,read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true (mem_space.mp f.property).1 _⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,qB B b w hj ha hd hk hy ht f.property,read_lift (l:=a) (m:=d+1) (j:=j) w (by omega) false (mem_space.mp f.property).1 _⟩

theorem inf_P (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ 2*v+1) :
    imageA (RingHom.id _) B w j t ⊓ imageB (RingHom.id _) B w j t ≤ (Ptarget B b w t).map (read w j) := by
  rintro _ ⟨⟨f,rfl⟩,⟨g,he⟩⟩
  have fa := qA B b w hj ha hd hk hy ht f.property
  have gb := qB B b w hj ha hd hk hy ht g.property
  have eq : LA B b w t f.val = LB B b w t g.val := by
    apply sub_eq_zero.mp
    apply zero_front B b hk ((Qtarget B b w t).sub_mem fa gb)
    intro i
    rw [Pi.sub_apply,sub_eq_zero]
    exact equal_front hj hy ht (mem_space.mp f.property).1 (mem_space.mp g.property).1 he.symm i
  refine ⟨LA B b w t f.val,?_,read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true (mem_space.mp f.property).1 _⟩
  refine mem_space.mpr ⟨(mem_space.mp fa).1,fun r => ?_⟩
  cases hr : ix a d r with
  | inl p => exact pA B b w hj ha hd hk hy ht f.property r p hr
  | inr q =>
    rw [eq]
    exact pB B b w hj ha hd hk hy ht g.property r q hr

end
#print axioms sup_Q
#print axioms inf_P
end
end Harborth.ThreeOdd47.Mixed

