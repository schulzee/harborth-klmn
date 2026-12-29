import CountSpacePool
import CountSpaceInterp
import CountSpaceStep

namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α] [Fintype ι]
variable [DecidableEq K] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ)

omit [Fintype α] [Fintype ι] in
theorem pool_eval (S : Finset ι) (z : K) (hz : ∀ i, y i ≠ z) :
    pool y U h S ≤ ((space y U (h+1)).map (ev z)).comap (ev z) := by
  have h1 (i : ι) (p : α → K[X]) (hp : p ∈ loose y U h i) :
      ev z p ∈ (space y U (h+1)).map (ev z) := by
    rw [← Submodule.smul_mem_iff _ (sub_ne_zero.mpr (hz i).symm),← ev_times]
    refine ⟨times (y i) p,mem_space.mpr ⟨(times_box ..).mpr (mem_space.mp hp).1,?_⟩,rfl⟩
    intro j
    rw [ev_times]
    by_cases eq : y j = y i
    · simp [eq]
    have := (mem_space.mp hp).2 j
    rw [if_neg eq] at this
    exact (U j).smul_mem _ this
  refine _root_.sup_le ?_ (Finset.sup_le fun i _ p hp => h1 i p hp)
  intro p hp
  obtain ⟨hb,hv⟩ := mem_space.mp hp
  refine ⟨p,mem_space.mpr ⟨mem_box.mpr fun i => ?_,hv⟩,rfl⟩
  exact (mem_box.mp hb i).trans (by exact_mod_cast Nat.lt_succ_self h)

theorem pool_bound [Infinite K] :
    (finrank K (pool y U h univ) : ℤ) ≤
      h*((finrank K (space y U (h+1)) : ℤ) - finrank K (space y U h)) := by
  let B := (Set.range y)ᶜ
  let _ : Infinite B := (Set.finite_range y).infinite_compl.to_subtype
  let z : Fin h → K := fun i => (Infinite.natEmbedding B i.val).val
  have inj : Function.Injective z := fun i j eq =>
    Fin.ext ((Infinite.natEmbedding B).injective (Subtype.ext eq))
  have hz (j : Fin h) (i : ι) : y i ≠ z j :=
    fun eq => (Infinite.natEmbedding B j.val).property ⟨i,eq⟩
  let V (i : Fin h) := (space y U (h+1)).map (ev (z i))
  let f : pool y U h univ →ₗ[K] ((i : Fin h) → V i) :=
    { toFun := fun p i => ⟨ev (z i) p.val,pool_eval y U h univ _ (hz i) p.property⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have fi : Function.Injective f := by
    intro p q eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply box_zero_of_le inj (pool_box y U h _ (Submodule.sub_mem _ p.property q.property))
      (by simp)
    intro i
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (congrFun eq i)
  have le := LinearMap.finrank_le_finrank_of_injective fi
  rw [finrank_pi_fintype] at le
  have eq (i : Fin h) : (finrank K (V i) : ℤ) =
      (finrank K (space y U (h+1)) : ℤ) - finrank K (space y U h) := by
    unfold V
    have := step y U h _ (hz i)
    omega
  zify at le
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  exact le

#print axioms pool_bound
end
end Harborth.EvenStage.Positive.Filtration

