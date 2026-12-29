import TwoOdd47PairedSplit
import ThreeOdd47LiftLabels
import ThreeOdd47Vander
namespace Harborth.TwoOdd47.Paired
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.ThreeOdd47.Slot.Lim (y_ne x_ne)
abbrev TestIx (a b j : ℕ) := Box (a+(j+1)) (b+(j+1)) (a+b+1)

def mix (a b l m : ℕ) (t : K a b) :=
  fromBlocks (zeroA a b l m)
    (Matrix.of fun r i => t * x r.1 * zeroA a b l m r i)
    (Matrix.of fun r i => t * (y r.1)⁻¹ * zeroB a b l m r i)
    (zeroB a b l m)

def dual (a b L N : ℕ) (t : K a b) :=
  fromBlocks (zeroB a b L N)ᵀ
    (Matrix.of fun i r => t * x r.1 * zeroA a b L N r i)
    (Matrix.of fun i r => t * (y r.1)⁻¹ * zeroB a b L N r i)
    (zeroA a b L N)ᵀ

def moments (G : B1 a b n) (v : Fin n) (l m L N : ℕ) :=
  fromBlocks (test G v l m L N) 0 0 (test G v l m L N)
def sys (G : B1 a b n) (v : Fin n) (j : ℕ) (t : K a b) :=
  coeffs (mix a b (a-j) (b-j) t)
    (moments G v (a-j) (b-j) (a+(j+1)) (b+(j+1)))
    (dual a b (a+(j+1)) (b+(j+1)) t)

lemma injectDual (ha : 2 ≤ a) (hb : 2 ≤ b) (j : ℕ) :
    Function.Injective (dual a b (a+(j+1)) (b+(j+1)) 0).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext z
  rcases z with ⟨q,r⟩|⟨p,r⟩
  · exact congrFun (distinguish_any (n:=b+(j+1)) (by omega) (by omega)
      (show 3 ≤ a+b+1 by omega) (Sum.inr : O b → T a b) Sum.inr_injective
      (fun i => f (.inl (i,r))) (by
        intro m n
        have h := congrFun hf (.inl (r,m,n))
        simpa [dual,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct,
          zeroB,y,Fintype.sum_prod_type,ite_mul] using h)) q
  · exact congrFun (distinguish_any (n:=a+(j+1)) (by omega) (by omega)
      (show 3 ≤ a+b+1 by omega) (Sum.inl : O a → T a b) Sum.inl_injective
      (fun i => f (.inr (i,r))) (by
        intro m n
        have h := congrFun hf (.inr (m,r,n))
        simpa [dual,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct,
          zeroA,x,Fintype.sum_prod_type,ite_mul] using h)) p

lemma limit (G : B1 a b n) (v : Fin n) (j : ℕ) :
    finrank (K a b) (sys G v j 0) ≤ sigmaA G v (j+1) + sigmaB G v (j+1) := by
  let A := coeffs (zeroA a b (a-j) (b-j)) (test G v (a-j) (b-j) (a+(j+1)) (b+(j+1)))
    (zeroB a b (a+(j+1)) (b+(j+1)))ᵀ
  let B := coeffs (zeroB a b (a-j) (b-j)) (test G v (a-j) (b-j) (a+(j+1)) (b+(j+1)))
    (zeroA a b (a+(j+1)) (b+(j+1)))ᵀ
  have mem (f : sys G v j 0) : f.val ∘ Sum.inl ∈ A ∧ f.val ∘ Sum.inr ∈ B := by
    obtain ⟨h,u,hu⟩ := f.property
    have h := mem_ker.mp h
    refine ⟨⟨mem_ker.mpr ?_, u ∘ Sum.inl, ?_⟩, ⟨mem_ker.mpr ?_, u ∘ Sum.inr, ?_⟩⟩
    · funext i
      simpa [mix,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct] using congrFun h (.inl i)
    · funext i
      simpa [moments,dual,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct,vecMul,mul_comm] using congrFun hu (.inl i)
    · funext i
      simpa [mix,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct] using congrFun h (.inr i)
    · funext i
      simpa [moments,dual,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct,vecMul,mul_comm] using congrFun hu (.inr i)
  let F : sys G v j 0 →ₗ[K a b] A × B :=
    { toFun := fun f => (⟨f.val ∘ Sum.inl,(mem f).1⟩,⟨f.val ∘ Sum.inr,(mem f).2⟩)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun (congrArg (fun z : A × B => z.1.val) h) i
    | inr i => exact congrFun (congrArg (fun z : A × B => z.2.val) h) i
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod] at bound
  unfold sigmaA sigmaB SA SB
  rw [show a+1-(j+1)=a-j by omega,show b+1-(j+1)=b-j by omega]
  exact bound

#print axioms injectDual
#print axioms limit
end
end Harborth.TwoOdd47.Paired


