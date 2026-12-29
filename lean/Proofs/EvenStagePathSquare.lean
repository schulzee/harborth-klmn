import EvenStageRep

/-! Card 202. The path square for any enlarged-support half and either
the original or an exact successor polynomial. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ} (D : Data K (2*a) (2*d))
    (r : Fin (2*a)) (t : Fin (2*d))

def Pmask : Mask K a d := fun b c i => D.matrix b t c i - D.matrix r t c i
def Vmask : Vertical K a d := fun i c j => D.matrix r i c j
def Ftest (W : Func K) := tests D.x D.u (Pmask D r t) (Vmask D r) W
def keyValue (F : Tests K) (m : Pair a d) :=
  gap F m.1.2 m.2.2 (m.1.1+1) m.2.1 + gap F m.1.2 m.2.2 m.1.1 (m.2.1+1)

lemma binary_mask (b c i) : Pmask D r t b c i ^ 2 = Pmask D r t b c i := by
  have bit (p) : D.matrix p t c i ^ 2 = D.matrix p t c i := by unfold Data.matrix; split <;> simp
  simp only [Pmask,char2_sub_eq_add,CharTwo.add_sq,bit]

omit [CharP K 2] in
lemma key_value (W : Func K) (m : Pair a d) :
    keyValue (Ftest D r t W) m = D.quad (lift D.matrix (root r t))
      (fun u s v y => (s+y)*(u+v)*W u s v y*basis m u s v y) := by
  simp only [keyValue,Ftest,gap,tests,rawF,lifted,Pmask,Vmask,powerWeight,
    Data.quad,LinearMap.coe_mk,AddHom.coe_mk,lift_root,lagWt_eq_lagrangeWeight,
    ← Finset.sum_add_distrib,basis,mono]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [CharP K 2] in
lemma half_zero {A : Half K a d} {W : Func K}
    (ok : ∀ m, A m ≠ 0 → keyValue (Ftest D r t W) m = 0) :
    D.quad (lift D.matrix (root r t)) (fun u s v y =>
      (s+y)*(u+v)*W u s v y*part A u s v y) = 0 := by
  let U (m : Pair a d) : Func K := fun u s v y =>
    (s+y)*(u+v)*W u s v y*basis m u s v y
  have eq : (fun u s v y => (s+y)*(u+v)*W u s v y*part A u s v y) = ∑ m, A m • U m := by
    funext u s v y
    simp only [U,part_expand,Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [eq,map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases z : A m = 0
  · simp [z]
  rw [map_smul,smul_eq_mul]
  unfold U
  rw [← key_value,ok m z,mul_zero]

lemma square_as_quad (W : Func K) :
    initialSquare D.x D.u (lifted D.x D.u (Pmask D r t) (Vmask D r) W) =
      D.quad (lift D.matrix (root r t)) (fun u s v y => s*(u+v)*W u s v y^2) := by
  simp only [initialSquare,lifted,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,
    factor,lagWt_eq_lagrangeWeight]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have bit : (Pmask D r t p q j + Vmask D r i q j)^2 = lift D.matrix (root r t) p i q j :=
    by simpa only [Data.along,Data.replaceLift,lift_root,Pmask,Vmask] using D.root_binary r t p i q j
  rw [mul_pow,bit]
  ring

theorem square_rep (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {A : Half K a d} {W : Func K} (rep : Represents A W) (hc : Crossed D W)
    (ok : ∀ m, A m ≠ 0 → keyValue (Ftest D r t W) m = 0) :
    rawS D.x D.u (restricted (D.tournaments adj) D.x D.u W) =
      initialSquare D.x D.u (lifted D.x D.u (Pmask D r t) (Vmask D r) W) := by
  let G : Func K := fun u s v y => y*(u+v)*W u s v y*part A u s v y
  have eq : G + flip G = (fun u s v y => (s+y)*(u+v)*W u s v y*part A u s v y) +
      (fun u s v y => s*(u+v)*W u s v y^2) := by
    funext u s v y
    simp only [G,flip,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
    rw [symm_rep rep u s v y,rep.2,CharTwo.add_sq]
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]
  have h := defect_half D ho adj (path_root r t) rep
  change D.defect (root r t) G = 0 at h
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply] at h
  rw [← map_add,eq,map_add,half_zero D r t ok,zero_add] at h
  rw [← row_rep D adj rep hc,square_as_quad]
  exact sub_eq_zero.mp h

#print axioms square_rep
end
end Harborth.EvenStage.OrderOne

