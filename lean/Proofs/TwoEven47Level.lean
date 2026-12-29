import TwoEven47Block

namespace Harborth.TwoEven47
open Matrix Module LinearMap Even47 Finset
noncomputable section
variable {a d : ℕ}

theorem rhsA_inj (h : 2 ≤ a+d) : Function.Injective (rhsA a d 0).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  suffices hh : ∀ i : Fin a, (fun q => f (i,q)) = 0 by
    funext p
    exact congrFun (hh p.1) p.2
  intro i
  apply distinguish (n:=d) h Sum.inr Sum.inr_injective
  intro j b
  have z := congrFun hf (i,j,b)
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsA,of_apply,
    Fintype.sum_prod_type,ite_mul,zero_mul,Pi.zero_apply] at z
  rw [sum_comm] at z
  simpa [u] using z

theorem rhsB_inj (h : 2 ≤ a+d) : Function.Injective (rhsB a d 0).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  suffices hh : ∀ j : Fin d, (fun p => f (j,p)) = 0 by
    funext p
    exact congrFun (hh p.1) p.2
  intro j
  apply distinguish (n:=a) h Sum.inl Sum.inl_injective
  intro i b
  have z := congrFun hf (i,j,b)
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsB,of_apply,
    Fintype.sum_prod_type,ite_mul,zero_mul,Pi.zero_apply] at z
  rw [sum_comm] at z
  simpa [s] using z

set_option maxHeartbeats 600000 in
theorem level_zero (G : B1 a d) (h : 2 ≤ a+d) :
    finrank (K a d) (spaceA G 0) = finrank (K a d) (spaceB G 0) := by
  have keyA : ker (zeroA a d 0).mulVecLin = ker (rhsB a d 0)ᵀ.mulVecLin := by
    apply Submodule.ext
    intro x
    simp only [mem_ker,mulVecLin_apply,mulVec,dotProduct,funext_iff,Pi.zero_apply,
      zeroA,rhsB,transpose_apply,of_apply]
    constructor <;> intro g r <;> simpa only [Prod.fst_swap,Prod.snd_swap,eq_comm] using! g r.swap
  have keyB : ker (zeroB a d 0).mulVecLin = ker (rhsA a d 0)ᵀ.mulVecLin := by
    apply Submodule.ext
    intro x
    simp only [mem_ker,mulVecLin_apply,mulVec,dotProduct,funext_iff,Pi.zero_apply,
      zeroB,rhsA,transpose_apply,of_apply]
    constructor <;> intro g r <;> simpa only [Prod.fst_swap,Prod.snd_swap,eq_comm] using! g r.swap
  have hs : (moments G 0)ᵀ = moments G 0 := by
    ext i j
    simp only [moments,transpose_apply,of_apply,Nat.add_comm]
  unfold spaceA spaceB
  rw [keyA,keyB]
  apply block_symmetry (moments G 0) (rhsB a d 0) (rhsA a d 0) hs _ (rhsB_inj h) (rhsA_inj h)
  simp [A]
  ring

#print axioms level_zero
end
end Harborth.TwoEven47
