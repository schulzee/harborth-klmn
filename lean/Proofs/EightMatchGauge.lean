import EightLocalDefs

/-! §8, the eight-label case. Gauges on a block after omission of rows
or columns. The proof applies one coordinate at a time. -/
namespace Harborth.EvenStage.Eight
open Finset
namespace Matching
variable {ι : Type} {M : ι → Mask} {O S : Finset Ix}

lemma fresh {T : Finset Ix} (h : T.card < 8) : ∃ i, i ∉ T := by
  by_contra! all
  have e : T = univ := eq_univ_of_forall all
  simp [e,Ix] at h

lemma fresh3 (h : O.card ≤ 4) (a b c : Ix) :
    ∃ j, j ∉ O ∧ a ≠ j ∧ b ≠ j ∧ c ≠ j := by
  obtain ⟨j,hj⟩ := fresh (T:=insert a (insert b (insert c O))) (by
    have := card_insert_le a (insert b (insert c O))
    have := card_insert_le b (insert c O)
    have := card_insert_le c O
    omega)
  simp only [mem_insert,not_or] at hj
  exact ⟨j,hj.2.2.2,Ne.symm hj.1,Ne.symm hj.2.1,Ne.symm hj.2.2.1⟩

lemma equal {a b : Ix} (e : ¬ Edge M O a b) (k : ι) {j l : Ix}
    (hj : j ∉ O) (hl : l ∉ O) (aj : a ≠ j) (bj : b ≠ j)
    (al : a ≠ l) (bl : b ≠ l) :
    (M k a j ^^ M k b j) = (M k a l ^^ M k b l) := by
  by_cases h : a = b
  · subst b; simp
  exact of_not_not fun ne => e ⟨h,k,j,l,hj,hl,aj,bj,al,bl,ne⟩

lemma bit (a b c d f : Bool) (e : (a ^^ b) = (c ^^ d)) :
    a = ((c ^^ f) ^^ ((d ^^ f) ^^ b)) := by decide +revert

lemma gauge (ho : O.card ≤ 4) (hs : S.card ≤ 1)
    (ind : ∀ a b, a ∉ S → b ∉ S → ¬ Edge M O a b) (k : ι) : Gauge (M k) S O := by
  obtain ⟨r,hr⟩ := fresh (T:=S) (by omega)
  choose q hq hqi hqr _ using fun i => fresh3 ho i r r
  choose p hp hpj _ _ using fun j => fresh3 (show S.card ≤ 4 by omega) j j j
  let A i := M k i (q i) ^^ M k r (q i)
  have row (i) (hi : i ∉ S) (j) (hj : j ∉ O) (ij : i ≠ j) (rj : r ≠ j) :
      A i = (M k i j ^^ M k r j) :=
    equal (ind i r hi hr) k (hq i) hj (hqi i) (hqr i) ij rj
  refine ⟨A,fun j => A (p j) ^^ M k (p j) j,?_⟩
  intro i j ij hi hj
  obtain ⟨z,hz,iz,pz,rz⟩ := fresh3 ho i (p j) r
  have e := equal (ind i (p j) hi (hp j)) k hj hz ij (Ne.symm (hpj j)) iz pz
  dsimp only
  rw [row i hi z hz iz rz,row (p j) (hp j) z hz pz rz]
  exact bit _ _ _ _ _ e

#print axioms gauge
end Matching
end Harborth.EvenStage.Eight
