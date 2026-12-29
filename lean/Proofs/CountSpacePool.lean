import CountSpace

/-! Equation (3), card 224. Allow one missing condition at a time.
The extra dimensions add since each violation is confined to a distinct node. -/
namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α]

variable [DecidableEq K] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ)

abbrev loose (i : ι) := space y (fun j => if y j = y i then ⊤ else U j) h

def pool (S : Finset ι) := space y U h ⊔ S.sup (loose y U h)

omit [Fintype α] in
lemma pool_box (S : Finset ι) : pool y U h S ≤ box K α h := by
  exact _root_.sup_le inf_le_left (Finset.sup_le fun _ _ => inf_le_left)

instance pool_finite (S : Finset ι) : FiniteDimensional K (pool y U h S) :=
  FiniteDimensional.of_injective (Submodule.inclusion (pool_box y U h S))
    (Submodule.inclusion_injective _)

omit [Fintype α] in
lemma pool_ok (hy : Function.Injective y) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    pool y U h S ≤ (U i).comap (ev (y i)) := by
  refine _root_.sup_le (fun p hp => (mem_space.mp hp).2 i)
    (Finset.sup_le fun j hj => ?_)
  intro p hp
  have ne : y i ≠ y j := fun eq => hi (hy eq ▸ hj)
  have hz := (mem_space.mp hp).2 i
  rw [if_neg ne] at hz
  exact hz

theorem pool_dim (hy : Function.Injective y) (S : Finset ι) :
    (finrank K (pool y U h S) : ℤ) = finrank K (space y U h) +
      ∑ i ∈ S, ((finrank K (loose y U h i) : ℤ) - finrank K (space y U h)) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold pool; rw [Finset.sup_empty,sup_bot_eq]; simp
  | @insert i S hi ih =>
    have join : pool y U h (insert i S) = pool y U h S ⊔ loose y U h i := by
      unfold pool
      rw [Finset.sup_insert]
      ac_rfl
    have meet : pool y U h S ⊓ loose y U h i = space y U h := by
      apply le_antisymm
      · intro p hp
        refine mem_space.mpr ⟨pool_box y U h S hp.1,fun j => ?_⟩
        by_cases eq : y j = y i
        · rw [hy eq]; exact pool_ok y U h hy hi hp.1
        have hz := (mem_space.mp hp.2).2 j
        rwa [if_neg eq] at hz
      · refine le_inf le_sup_left ?_
        intro p hp
        obtain ⟨hb,hv⟩ := mem_space.mp hp
        refine mem_space.mpr ⟨hb,fun j => ?_⟩
        split
        · trivial
        exact hv j
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (pool y U h S) (loose y U h i)
    rw [meet] at eq
    rw [join,sum_insert hi]
    omega

end
end Harborth.EvenStage.Positive.Filtration

