import EvenTranslateAction
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

def extract (A : Array4 K[X] m n) (N : ℕ) : Array4 K m n :=
  fun i j k l => (A i j k l).coeff N

lemma extract_alt {A : Array4 K[X] m n} (h : Alt4 A) (N : ℕ) :
    Alt4 (extract A N) := by
  exact ⟨fun i j k l => congrArg (fun p : K[X] => p.coeff N) (h.1 i j k l),
    fun i k => by rw [extract,h.2,coeff_zero]⟩

lemma max_coeff {A : Array4 K[X] m n} (h : A ≠ 0) :
    ∃ N, extract A N ≠ 0 ∧ ∀ i j k l, (A i j k l).natDegree ≤ N := by
  classical
  let p := fun i : I m × I m × I n × I n => A i.1 i.2.1 i.2.2.1 i.2.2.2
  let t := Finset.univ.filter fun i => p i ≠ 0
  have ht : t.Nonempty := by
    by_contra hn
    apply h
    funext i j k l
    by_contra nz
    exact hn ⟨(i,j,k,l),Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
  obtain ⟨i,hi,top⟩ := t.exists_max_image (fun i => (p i).natDegree) ht
  refine ⟨(p i).natDegree,?_,?_⟩
  · intro e
    exact (leadingCoeff_ne_zero.mpr (Finset.mem_filter.mp hi).2)
      (congrFun (congrFun (congrFun (congrFun e i.1) i.2.1) i.2.2.1) i.2.2.2)
  · intro j k l r
    by_cases nz : A j k l r = 0
    · simp [nz]
    exact top (j,k,l,r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩)

lemma shifted (c : I m → K[X]) (f N : ℕ) :
    ((shiftSlice c Fin.val).coeff N).coeff f =
      (∑ i, c i * bin K i.val f).coeff N := by
  rw [← swap_coeff]
  unfold shiftSlice
  simp only [map_sum,map_mul,map_pow,map_add,Bivariate.swap_map_C,Bivariate.swap_X,
    Bivariate.swap_Y,add_comm (C X),finsetSum_coeff,coeff_C_mul,bin]

lemma hit {A : Array4 K[X] m n} {N : ℕ}
    (bound : ∀ i j k l, (action A i j k l).natDegree ≤ N)
    {f g : I m} {k l : I n} (nz : extract (action A) N f g k l ≠ 0) :
    SliceHit K f.val (fun i => ∃ p q : I m, p.val = i ∧ g.val ≤ q.val ∧ A p q k l ≠ 0) := by
  let c (i : I m) := ∑ j, A i j k l * bin K j.val g.val
  refine ⟨m+1,N,c,Fin.val,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    refine ⟨i,j,rfl,?_,left_ne_zero_of_mul hj⟩
    exact le_of_not_gt (fun h => hj (by rw [bin_zero _ _ h,mul_zero]))
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    ext i
    rw [shifted,coeff_zero]
    by_cases h : i < m+1
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (bound ⟨i,h⟩ g k l) hr)
    have z (j : I m) : bin K j.val i = 0 := bin_zero _ _ (by unfold I at j; omega)
    simp [z]
  · rw [shifted]; exact nz
#print axioms hit
end
end Harborth.EvenStage.OrderOne.Shift
