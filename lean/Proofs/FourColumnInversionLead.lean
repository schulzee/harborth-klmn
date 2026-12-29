import FourColumnInversionPole
import FourColumnInversionTop
import FourColumnFactor

/-! The normalized leading tensor on four columns. Fixed-column residues
eliminate the top row coefficient. Its transpose eliminates the other. -/
namespace Harborth.BasePaper.Spoke.Four
open NoPole Harborth.ParallelSmallOdd Polynomial Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a h : ℕ}

theorem leading_tensor (φ : K →+* Fr K) (U : I a h → I a h → K)
    (sp : Supported U) {B c} (reg : Regular (mapped φ U) B c)
    (s : Fin (2*a+1) → K) (T u : Fin 4 → K)
    (hs : Function.Injective s) (hu : Function.Injective u) (nu : ∀ i, u i ≠ 0)
    (ft : ∀ i, φ (T i) = (δ K*cst K (u i))⁻¹)
    (vert : ∀ i r, D1 U (T i) (s r) = 0) :
    ∃ W : NoPole.Tensor K a 3, W ≠ 0 ∧ (∀ i j, 3 < i.val+j.val → W i j = 0) ∧
      (∀ x y z w : K, ev _ y w (NoPole.sample W x z) = ev _ w y (NoPole.sample W z x)) ∧
      ∀ x y z w : K, ev _ y w (NoPole.sample W x z) = (runP B x y z w).eval 0 := by
  let := (RingHom.charP_iff_charP φ 2).mp (inferInstance : CharP K 2)
  have sup : Supported (low B) := fun p q ne => reg.sp p q (fun e => ne (by simp [low,e]))
  obtain ⟨V,ne,tot,evV,top⟩ := pack _ reg.ne sup
  have eval (x y z w) : ev _ y w (NoPole.sample V x z) = (runP B x y z w).eval 0 :=
    (evV _ _ _ _).trans (initial_run _ _ _ _ _).symm
  have sym (x y z w) : ev _ y w (NoPole.sample V x z) = ev _ w y (NoPole.sample V z x) := by
    rw [evV,evV,sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [low,low,reg.sy q p]
    ring
  obtain ⟨W,hw,zw⟩ := caps u hu V sym (fun i j y =>
    (top _ _ _).trans (top_zero B _ _ _ (nu i)
      (pole_vanish φ U reg sp s hs _ _ _ _ (nu i) (nu j) (ft i) (vert i))))
  have eq (x y z w) : ev _ y w (NoPole.sample W x z) = ev _ y w (NoPole.sample V x z) := by
    simp only [NoPole.sample,map_sum,map_smul,hw]
  refine ⟨W,?_,fun i j h => (zw i j).mpr (tot i j h),?_,fun x y z w =>
    (eq x y z w).trans (eval x y z w)⟩
  · intro h
    apply ne
    funext i j
    exact (zw i j).mp (congrFun (congrFun h i) j)
  · intro x y z w
    rw [eq,eq,sym]
end
end Harborth.BasePaper.Spoke.Four
