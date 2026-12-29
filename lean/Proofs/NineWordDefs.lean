import NineMatchDefs
namespace Harborth.EvenStage.Nine
open Finset
abbrev Word := Ix → Ix → Bool
def differ (A B : Word) : Finset Ix := univ.filter fun i => A i ≠ B i
@[simp] theorem mem_differ {A B : Word} {i} : i ∈ differ A B ↔ A i ≠ B i := by simp [differ]

namespace Words
variable {A B C X Z : Word} {i j k : Ix}

def Ray (Z A : Word) (i : Ix) := A i ≠ Z i ∧ ∀ t, t ≠ i → A t = Z t

lemma cover (dist : (differ A B).card ≤ 2) (ij : i ≠ j)
    (si : A i ≠ B i) (sj : A j ≠ B j) (t : Ix) (ti : t ≠ i) (tj : t ≠ j) :
    A t = B t := by
  by_contra ne
  have sub : ({t,i,j} : Finset Ix) ⊆ differ A B := by
    simp [Finset.insert_subset_iff,ne,si,sj]
  have h := (card_le_card sub).trans dist
  simp [ti,tj,ij] at h

lemma off (ray : Ray Z A i) (dist : (differ X A).card ≤ 2)
    (big : 2 ≤ (differ X Z).card) : X i ≠ Z i := by
  intro e
  have sub : insert i (differ X Z) ⊆ differ X A := by
    apply insert_subset
    · exact mem_differ.mpr (by rw [e]; exact Ne.symm ray.1)
    intro t ht
    have nz := mem_differ.mp ht
    have ne : t ≠ i := by rintro rfl; exact nz e
    exact mem_differ.mpr (by rw [ray.2 _ ne]; exact nz)
  have h := (card_le_card sub).trans dist
  rw [card_insert_of_notMem (by simp [e])] at h
  omega

end Words
end Harborth.EvenStage.Nine
