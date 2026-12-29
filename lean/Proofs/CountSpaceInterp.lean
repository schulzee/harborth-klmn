import CountSpace

/-! Card 224, Lemma 1. At width equal to the number of nodes, evaluation
identifies the filtered polynomial space with the product of the fibres.
The same interpolation preserves any common linear subspace. -/
namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
open scoped Classical
noncomputable section
variable {K ι α : Type} [Field K] [Fintype ι] {y : ι → K}
variable (hy : Function.Injective y)
include hy

private lemma reconstruct {p : α → K[X]} {h : ℕ}
    (hp : p ∈ box K α h) (le : h ≤ Fintype.card ι) (a : α) :
    p a = Lagrange.interpolate univ y (fun i => ev (y i) p a) := by
  classical
  refine Lagrange.eq_interpolate hy.injOn ?_
  rw [card_univ]
  exact lt_of_lt_of_le (mem_box.mp hp a) (by exact_mod_cast le)

theorem box_zero_of_le {p : α → K[X]} {h : ℕ}
    (hp : p ∈ box K α h) (le : h ≤ Fintype.card ι) (hz : ∀ i, ev (y i) p = 0) : p = 0 := by
  classical
  funext a
  rw [reconstruct hy hp le a]
  simp only [hz,Pi.zero_apply]
  exact map_zero _

theorem box_zero {p : α → K[X]} (hp : p ∈ box K α (Fintype.card ι))
    (hz : ∀ i, ev (y i) p = 0) : p = 0 :=
  box_zero_of_le hy hp le_rfl hz

theorem box_injective {h : ℕ} (le : h ≤ Fintype.card ι) :
    Function.Injective (fun p : box K α h => fun i => ev (y i) p.val) := by
  intro p q he
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine box_zero_of_le hy ((box K α h).sub_mem p.property q.property) le ?_
  intro i
  rw [map_sub,sub_eq_zero]
  exact congrFun he i

theorem inside_of_nodes {p : α → K[X]} {h : ℕ}
    (hp : p ∈ box K α h) (le : h ≤ Fintype.card ι)
    {W : Submodule K (α → K)} (hw : ∀ i, ev (y i) p ∈ W) : p ∈ inside W := by
  apply mem_inside.mpr
  intro z
  have eq : ev z p = ∑ i, (Lagrange.basis univ y i).eval z • ev (y i) p := by
    funext a
    rw [ev_apply,reconstruct hy hp le a,Lagrange.interpolate_apply,eval_finsetSum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval_mul,eval_C,mul_comm]
  rw [eq]
  exact W.sum_mem (fun i _ => W.smul_mem _ (hw i))

variable (U : ι → Submodule K (α → K))

theorem space_inside_eq (W : Submodule K (α → K)) {h : ℕ} (le : h ≤ Fintype.card ι) :
    space y U h ⊓ inside W = space y (fun i => U i ⊓ W) h := by
  ext p
  rw [Submodule.mem_inf,mem_space,mem_space]
  constructor
  · rintro ⟨⟨hp,hu⟩,hw⟩
    exact ⟨hp,fun i => ⟨hu i,mem_inside.mp hw _⟩⟩
  · rintro ⟨hp,hu⟩
    exact ⟨⟨hp,fun i => (hu i).1⟩,inside_of_nodes hy hp le (fun i => (hu i).2)⟩

def spaceEquiv (inj : Function.Injective y) : space y U (Fintype.card ι) ≃ₗ[K] (∀ i, U i) := by
  let F : space y U (Fintype.card ι) →ₗ[K] (∀ i, U i) :=
    { toFun := fun p i => ⟨ev (y i) p.val,(mem_space.mp p.property).2 i⟩
      map_add' := by intros; funext i; apply Subtype.ext; exact map_add (ev (y i)) _ _
      map_smul' := by intros; funext i; apply Subtype.ext; exact map_smul (ev (y i)) _ _ }
  refine LinearEquiv.ofBijective F ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro p hz
    apply Subtype.ext
    exact box_zero inj (mem_space.mp p.property).1
      (fun i => congrArg Subtype.val (congrFun hz i))
  · intro v
    let p := fun a => Lagrange.interpolate univ y (fun i => (v i).val a)
    have eq (i) : ev (y i) p = (v i).val := by
      funext a
      exact Lagrange.eval_interpolate_at_node (fun i => (v i).val a) inj.injOn (mem_univ i)
    have hp : p ∈ box K α (Fintype.card ι) := by
      refine mem_box.mpr fun a => ?_
      rw [← card_univ]
      exact Lagrange.degree_interpolate_lt _ inj.injOn
    exact ⟨⟨p,mem_space.mpr ⟨hp,fun i => by rw [eq]; exact (v i).property⟩⟩,
      funext fun i => Subtype.ext (eq i)⟩

variable [Fintype α]

theorem space_dim : finrank K (space y U (Fintype.card ι)) = ∑ i, finrank K (U i) := by
  rw [(spaceEquiv U hy).finrank_eq]
  exact finrank_pi_fintype K

theorem space_inside_dim (W : Submodule K (α → K)) :
    finrank K (space y U (Fintype.card ι) ⊓ inside W : Submodule K (α → K[X])) =
      ∑ i, finrank K (U i ⊓ W : Submodule K (α → K)) := by
  rw [space_inside_eq hy U W le_rfl,space_dim hy]

#print axioms box_zero_of_le
#print axioms space_dim
#print axioms space_inside_dim
end
end Harborth.EvenStage.Positive.Filtration
