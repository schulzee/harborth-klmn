import TwoEven47ExchangeMatrix
namespace Harborth.TwoEven47.Exchange
open Even47 Even47.Ordered Even47.Path Finset Harborth.TwoEven47.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000
open Even47.Limits Harborth.EvenStage.OrderOne.Shift

variable {D : B1 a d}

def vec (f : Vec a d j) : Vec d a j := fun i => extK (f (bx.symm i))

theorem vec_mem {f : Vec a d j} (h : f ∈ specB D j) : vec f ∈ specA (graph D) j := by
  obtain ⟨h0,c,hc⟩ := h
  refine ⟨LinearMap.mem_ker.mpr ?_,fun i => extK (c i),?_⟩
  · funext r
    have e := congrArg extK (congrFun (LinearMap.mem_ker.mp h0) r)
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.zero_apply,
      map_sum,map_mul,eq_flip,map_zero] at e ⊢
    rw [← (bx : Box a d j ≃ Box d a j).sum_comp]
    simpa only [vec,Equiv.symm_apply_apply] using e
  · funext u
    obtain ⟨t,rfl⟩ := (tx : Tests a d j ≃ Tests d a j).surjective u
    have e := congrArg extK (congrFun hc t)
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,map_sum,map_mul,
      rhs_flip,mat_flip] at e ⊢
    conv_rhs => rw [← (bx : Box a d j ≃ Box d a j).sum_comp]
    simpa only [vec,Equiv.symm_apply_apply] using e

def small (f : Small a d j) : Small d a j := fun i => scalar (f (bx.symm i))

theorem small_mem {f : Small a d j} (h : f ∈ limB D j) : small f ∈ limA (graph D) j := by
  obtain ⟨p,⟨v,hv,hp⟩,hc⟩ := h
  refine ⟨fun i => (p (bx.symm i)).map scalar.toRingHom,⟨vec v,vec_mem hv,?_⟩,?_⟩
  · funext i
    have e := congrArg extK (congrFun hp (bx.symm i))
    change extK (eps (K a d) ^ min i.2.2.val d * v (bx.symm i)) =
      extK (inc (p (bx.symm i))) at e
    rw [map_mul,map_pow,ext_eps,ext_inc] at e
    exact e
  · intro i
    rw [Polynomial.coeff_map,hc]
    rfl

def forward (x : ↥(limB D j)) : ↥(limA (graph D) j) := ⟨small x.val,small_mem x.property⟩

theorem forward_inj : Function.Injective (forward (D:=D) (j:=j)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have e := congrFun (congrArg Subtype.val h) (bx i)
  change scalar (x.val (bx.symm (bx i))) = scalar (y.val (bx.symm (bx i))) at e
  exact scalar.injective e

#print axioms forward_inj
end
end Harborth.TwoEven47.Exchange
