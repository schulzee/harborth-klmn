import NineWordTriangle
namespace Harborth.EvenStage.Nine.Words
open Finset
variable {A B C : Word} {i j k : Ix}

lemma make_fork (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ba : (differ B A).card ≤ 2) (ca : (differ C A).card ≤ 2)
    (x : B i ≠ A i) (y : B j ≠ A j) (z : C k ≠ A k) (e : C i = B i) :
    ∃ Z, Fork Z A B C i j k := by
  let Z : Word := Function.update A i (B i)
  have hi : Z i = B i := by simp [Z]
  have away (t) (ht : t ≠ i) : Z t = A t := by simp [Z,ht]
  refine ⟨Z,ij,ik,jk,⟨by rw [hi]; exact x.symm,fun t h => (away t h).symm⟩,
    ⟨by rw [away _ ij.symm]; exact y,?_⟩,⟨by rw [away _ ik.symm]; exact z,?_⟩⟩
  · intro t tj
    by_cases ti : t = i
    · subst t; exact hi.symm
    rw [away _ ti]
    exact cover ba ij x y t ti tj
  · intro t tk
    by_cases ti : t = i
    · subst t; exact e.trans hi.symm
    rw [away _ ti]
    exact cover ca ik (by rw [e]; exact x) z t ti tk

lemma fork_of_three (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ba : (differ B A).card ≤ 2) (ca : (differ C A).card ≤ 2) (cb : (differ C B).card ≤ 2)
    (x : B i ≠ A i) (y : B j ≠ A j) (z : C k ≠ A k) :
    ∃ Z i j k, Fork Z A B C i j k := by
  by_cases eq : C i = B i
  · obtain ⟨Z,f⟩ := make_fork ij ik jk ba ca x y z eq
    exact ⟨Z,i,j,k,f⟩
  have ck : C k ≠ B k := by rw [cover ba ij x y k ik.symm jk.symm]; exact z
  obtain ⟨Z,f⟩ := make_fork ij.symm jk ik ba ca y x z (cover cb ik eq ck j ij.symm jk)
  exact ⟨Z,j,i,k,f⟩
end Harborth.EvenStage.Nine.Words
