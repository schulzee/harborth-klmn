import TwoEven47Diff
namespace Harborth.TwoEven47
open Even47 Finset Polynomial Harborth.EvenStage.Positive.Filtration TraceSystem Module
noncomputable section
variable {a d n t j : ℕ} (B : Table a d n) (b : Fin n) (y : Fin n → K a d)

theorem p_to_q (r : A (a+d)) :
    LinearMap.ker (P (block B) labels y b t r).mulVecLin ≤
      LinearMap.ker (Q (block B) labels y b t r).mulVecLin := by
  intro v h
  rw [mem_Q]
  intro i
  have z := ((mem_P _ _ _ _ _ _).mp h).2
  rw [z,z,mul_zero]

theorem qA (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t) :
    LA B b y t f ∈ Qtarget B b y t := by
  refine mem_space.mpr ⟨lift_width f _,fun r => ?_⟩
  cases hr : index a d r with
  | inl p => exact p_to_q B b y r (pA B b y hk hy ht hf r p hr)
  | inr q =>
    rw [mem_Q]
    intro i
    rw [LA,diff_eval B b y (mem_space.mp hf).1,diff_eval B b y (mem_space.mp hf).1,
      labels,nodes,hr]
    exact backQ_B B b y hy hf i q

theorem qB (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t) :
    LB B b y t f ∈ Qtarget B b y t := by
  refine mem_space.mpr ⟨lift_width f _,fun r => ?_⟩
  cases hr : index a d r with
  | inr q => exact p_to_q B b y r (pB B b y hk hy ht hf r q hr)
  | inl p =>
    rw [mem_Q]
    intro i
    rw [LB,diff_eval B b y (mem_space.mp hf).1,diff_eval B b y (mem_space.mp hf).1,
      labels,nodes,hr]
    exact backQ_A B b y hy hf i p

theorem sup_Q (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n) :
    imageA B y j t ⊔ imageB B y j t ≤ (Qtarget B b y t).map (read y j) := by
  apply sup_le
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,qA B b y hk hy ht f.property,read_lift y (mem_space.mp f.property).1 _⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,qB B b y hk hy ht f.property,read_lift y (mem_space.mp f.property).1 _⟩

theorem inf_P (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n) :
    imageA B y j t ⊓ imageB B y j t ≤ (Ptarget B b y t).map (read y j) := by
  rintro _ ⟨⟨f,rfl⟩,⟨g,he⟩⟩
  have fa := qA B b y hk hy ht f.property
  have gb := qB B b y hk hy ht g.property
  have eq : LA B b y t f.val = LB B b y t g.val := by
    apply sub_eq_zero.mp
    apply zero_front B b hk ((Qtarget B b y t).sub_mem fa gb)
    intro i
    rw [Pi.sub_apply,sub_eq_zero]
    exact equal_front hy ht (mem_space.mp f.property).1 (mem_space.mp g.property).1 he.symm i
  refine ⟨LA B b y t f.val,?_,read_lift y (mem_space.mp f.property).1 _⟩
  refine mem_space.mpr ⟨(mem_space.mp fa).1,fun r => ?_⟩
  cases hr : index a d r with
  | inl p => exact pA B b y hk hy ht f.property r p hr
  | inr q =>
    rw [eq]
    exact pB B b y hk hy ht g.property r q hr

#print axioms sup_Q
#print axioms inf_P
end
end Harborth.TwoEven47
