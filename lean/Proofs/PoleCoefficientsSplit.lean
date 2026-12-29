import PoleCoefficientsBasis
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.EvenScalar.Grid.Odd Finset
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}

def splitSpace (a d L : ℕ) : Submodule K (Func K) where
  carrier := {W | ∃ P, Decomposition a d L W P}
  zero_mem' := by
    refine ⟨0,fun _ _ => Submodule.zero_mem _,?_⟩
    have e (i : ℕ) : prepend i (0 : Harborth.EvenScalar.Tri K) = 0 := by
      funext u s v y; simp [prepend]
    simp [e]
  add_mem' := by
    rintro W U ⟨P,hp,zp⟩ ⟨Q,hq,zq⟩
    refine ⟨P+Q,fun i hi => Submodule.add_mem _ (hp i hi) (hq i hi),?_⟩
    have e (i : ℕ) : prepend (d-1+i) ((P+Q) i) =
        prepend (d-1+i) (P i) + prepend (d-1+i) (Q i) := by
      funext u s v y; simp [prepend,mul_add]
    simp only [e,sum_add_distrib,add_sub_add_comm]
    exact Submodule.add_mem _ zp zq
  smul_mem' := by
    rintro c W ⟨P,hp,zp⟩
    refine ⟨c • P,fun i hi => Submodule.smul_mem _ c (hp i hi),?_⟩
    have e (i : ℕ) : prepend (d-1+i) ((c • P) i) =
        c • prepend (d-1+i) (P i) := by
      funext u s v y; simp [prepend]; ring
    simp only [e,← Finset.smul_sum,← smul_sub]
    exact Submodule.smul_mem _ c zp

lemma split_mono {f e g h : ℕ} (hd : 2 ≤ d) (w : eligible a d L f e g h) :
    mono f e g h ∈ splitSpace (K:=K) a d L := by
  unfold eligible Allowed Fits drop at w
  by_cases small : f ≤ d-2
  · refine ⟨0,fun _ _ => Submodule.zero_mem _,?_⟩
    have eq (i : ℕ) : prepend i (0 : Harborth.EvenScalar.Tri K) = 0 := by
      funext u s v y; simp [prepend]
    simp only [Pi.zero_apply,eq,sum_const_zero,sub_zero]
    exact Submodule.subset_span ⟨_,_,_,_,small,by omega,rfl⟩
  let c := f+1-d
  have cl : c ≤ L := by unfold c; omega
  let U : Harborth.EvenScalar.Tri K := fun s v y => s^e*v^g*y^h
  let P := fun j => if j=c then U else 0
  refine ⟨P,?_,?_⟩
  · intro j _
    unfold P
    split
    next h =>
      apply Submodule.subset_span
      refine ⟨e,g,_,?_,?_,?_,rfl⟩ <;> unfold c at * <;> omega
    exact Submodule.zero_mem _
  rw [sum_eq_single_of_mem c (mem_range.mpr (by omega))]
  · have eq : prepend (d-1+c) (P c) = mono f e g h := by
      funext u s v y
      simp only [prepend,show d-1+c=f by unfold c; omega,P,if_true,U,mono]; ring
    rw [eq,sub_self]; exact Submodule.zero_mem _
  intro j _ hj
  funext u s v y; simp [prepend,P,hj]

lemma split_family (hd : 2 ≤ d) (c : Shape a d L → K) :
    ∃ P, Decomposition a d L (family 0 c) P := by
  change family 0 c ∈ splitSpace a d L
  apply Submodule.sum_mem
  intro z _
  apply Submodule.smul_mem
  rw [basis_zero]
  apply Submodule.sub_mem
  · exact split_mono hd z.property.1
  · apply split_mono hd
    have h := z.property.1
    unfold eligible Allowed Fits at h ⊢; omega

end
end Harborth.PoleCoefficients
