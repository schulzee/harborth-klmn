import SplitAllReduction
/-! Card 142, (11)–(13). The trace and the inherited correction subspace. -/
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap
noncomputable section
variable {K I H X Z : Type} [Field K] [Fintype I]
  [AddCommGroup H] [Module K H] [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]
set_option maxHeartbeats 1600000

def test (B : H →ₗ[K] Z) (D : X →ₗ[K] Z) := (range D).mkQ.comp B

theorem image (B : H →ₗ[K] Z) (D : X →ₗ[K] Z) :
    (ker (B.coprod D)).map (fst K H X) = ker (test B D) := by
  ext h
  simp only [Submodule.mem_map,mem_ker,test,comp_apply,Submodule.Quotient.mk_eq_zero,
    Submodule.mkQ_apply,mem_range,Prod.exists,coprod_apply,fst_apply]
  constructor
  · rintro ⟨h,x,e,rfl⟩
    exact ⟨-x,by rw [map_neg];exact (eq_neg_of_add_eq_zero_left e).symm⟩
  rintro ⟨x,e⟩
  exact ⟨h,-x,by simp [e],rfl⟩

variable [FiniteDimensional K H] [FiniteDimensional K X]
theorem dimensions (B : H →ₗ[K] Z) (D : X →ₗ[K] Z) :
    finrank K (ker (B.coprod D)) = finrank K (ker (test B D)) + finrank K (ker D) := by
  have eq : (ker D).map (inr K H X) = ker (B.coprod D) ⊓ ker (fst K H X) := by
    ext z
    rcases z with ⟨h,x⟩
    simp [mem_ker,coprod_apply]
    aesop
  have inj : Function.Injective (inr K H X) := fun x y e => congrArg Prod.snd e
  have h := Projection.count (inr K H X) (ker D)
  rw [ker_eq_bot.mpr inj,inf_bot_eq,finrank_bot,add_zero] at h
  rw [← Projection.count (fst K H X) (ker (B.coprod D)),image,← eq,h]

theorem bound (S : Submodule (Fr K) (I → Fr K))
    (B : H →ₗ[K] Z) (D : X →ₗ[K] Z)
    (split : red S →ₗ[K] H × X) (inj : Function.Injective split)
    (compat : ∀ z, B (split z).1 + D (split z).2 = 0) :
    finrank (Fr K) S ≤ finrank K (ker (test B D)) + finrank K (ker D) := by
  rw [← rank_red,← dimensions,← LinearMap.finrank_range_of_inj inj]
  apply Submodule.finrank_mono
  rintro x ⟨z,rfl⟩
  exact mem_ker.mpr (compat z)
#print axioms bound
end
end Harborth.SplitAll.Trace
