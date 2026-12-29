import SplitAllMarkedEdges
import TierGroupsSwitch
namespace Harborth.SplitAll.Marked
open Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2]

lemma perturb_ok (W : R → K) (Z : J → K) (B : J → J → K) (A : R → R → K) :
    orthogonal (perturb W Z B A) ∧
      (∀ p i q j, perturb W Z B A p i q j = perturb W Z B A q j p i) ∧
      (∀ p i, perturb W Z B A p i p i = 0) := by
  refine ⟨?_,fun p i q j => by unfold perturb;ring,fun p i => ?_⟩
  · let M := fun p i q => Z i * A q p
    let N := fun p i j => W p * B j i
    have eq : perturb W Z B A = Tier.star M N + Tier.rev (Tier.star M N) := by
      funext p i q j
      simp only [perturb,Tier.star,Tier.rev,Pi.add_apply,M,N]
      ring
    intro X Y hx hy
    rw [eq,Tier.bil_add,Tier.bil_rev,Tier.star_zero _ _ _ _ hy,Tier.star_zero _ _ _ _ hx,zero_add]
  simp [perturb,CharTwo.add_self_eq_zero]

theorem pairing : orthogonal (hard K) ∧ Adjacency (hard K) ∧ ∀ p i, hard K p i p i = 1 := by
  obtain ⟨op,sp,dp⟩ := perturb_ok (wp K) (zp K) (bp K) (fp K)
  obtain ⟨om,sm,dm⟩ := perturb_ok (wm K) (zm K) (bm K) (fm K)
  refine ⟨?_,?_,?_⟩
  · intro X Y hx hy
    change bil (table K rb cb + perturb (wp K) (zp K) (bp K) (fp K) +
      perturb (wm K) (zm K) (bm K) (fm K)) X Y = 0
    rw [Tier.bil_add,Tier.bil_add,op X Y hx hy,om X Y hx hy,orth rb cb X Y hx hy,add_zero,add_zero]
  · intro p i q j
    rw [← adjacency (K:=K) rb cb p i q j,hard,hard,sp p i q j,sm p i q j];ring
  intro p i
  rw [hard,dp,dm,add_zero,add_zero]
  cases hr : rb p <;> cases hc : cb i <;> simp [table,entry,hr,hc,CharTwo.add_self_eq_zero]
#print axioms pairing
end
end Harborth.SplitAll.Marked
