import ParallelSmallOddLift
import PencilSpectralMoments
namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd Harborth.Upper Harborth.Ribbon Finset
noncomputable section
variable {l m n : ℕ} {K : Type} [Field K]

def marg (A : Fin l × Fin m → K) : Grid.Term l m → K
  | .inl i => ∑ j, A (i,j)
  | .inr j => ∑ i, A (i,j)

/-- Tree routing with row i and column j. -/
def fill (i : Fin l) (j : Fin m) : (Grid.Term l m → K) →ₗ[K] (Fin l × Fin m → K) where
  toFun v p := (if p.2 = j then v (.inl p.1) else 0) +
    (if p.1 = i then v (.inr p.2) + (if p.2 = j then ∑ t, v (.inr t) else 0) else 0)
  map_add' := by
    intro v w; funext p
    simp only [Pi.add_apply,sum_add_distrib]
    split_ifs <;> ring
  map_smul' := by
    intro a v; funext p
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum]
    split_ifs <;> ring

def joinChain (k : Fin n) (v : Grid.Term l m → K) (A : Fin l × Fin m → K) :
    Edge l m n → K
  | .inl p => A p
  | .inr (.inl (t,r)) => if r = k then v (.inr t) else 0
  | .inr (.inr (r,i)) => if r = k then v (.inl i) else 0

variable [CharP K 2]

lemma sum_marg (A : Fin l × Fin m → K) : ∑ u, marg A u = 0 := by
  simp only [Fintype.sum_sum_type,marg]
  rw [sum_comm,CharTwo.add_self_eq_zero]

omit [CharP K 2] in
lemma marg_add (A B : Fin l × Fin m → K) : marg (A+B) = marg A + marg B := by
  funext u; cases u <;> simp [marg,sum_add_distrib]

lemma marg_fill (i : Fin l) (j : Fin m) (v : Grid.Term l m → K) (hv : ∑ u, v u = 0) :
    marg (fill i j v) = v := by
  rw [Fintype.sum_sum_type] at hv
  funext u
  cases u with
  | inl a =>
    by_cases h : a = i <;> simp [marg,fill,h,sum_add_distrib,CharTwo.add_self_eq_zero]
  | inr b =>
    by_cases h : b = j
    · simp [marg,fill,h,sum_add_distrib]
      linear_combination hv
    · simp [marg,fill,h]

lemma cycle_marg (k : Fin n) (v : Grid.Term l m → K) (A : Fin l × Fin m → K)
    (h : cycle PL.first PL.lastV (joinChain k v A)) : marg A = v := by
  funext u
  cases u with
  | inl i =>
    have p := (Spectrum.stars h).1 i
    simpa [Fintype.sum_sum_type,starA,joinChain,marg,← CharTwo.sub_eq_add,sub_eq_zero] using p
  | inr j =>
    have p := (Spectrum.stars h).2.1 j
    simpa [Fintype.sum_sum_type,starB,joinChain,marg,← CharTwo.sub_eq_add,sub_eq_zero] using p

lemma cycle_join (k : Fin n) (v : Grid.Term l m → K) (A : Fin l × Fin m → K)
    (h : marg A = v) : cycle PL.first PL.lastV (joinChain k v A) := by
  subst v
  apply cycle_of_stars
  · intro a; simp [Fintype.sum_sum_type,starA,joinChain,marg,CharTwo.add_self_eq_zero]
  · intro b; simp [Fintype.sum_sum_type,starB,joinChain,marg,CharTwo.add_self_eq_zero]
  · intro r
    by_cases e : r = k
    · simpa [Fintype.sum_sum_type,starC,joinChain,e] using sum_marg A
    · simp [Fintype.sum_sum_type,starC,joinChain,e]

def gridChain (A : Fin l × Fin m → K) : Edge l m n → K
  | .inl p => A p
  | .inr _ => 0

omit [CharP K 2] in
lemma cycle_grid (A : Fin l × Fin m → K) (h : marg A = 0) :
    cycle PL.first PL.lastV (gridChain (n:=n) A) := by
  apply cycle_of_stars
  · intro i
    simpa [Fintype.sum_sum_type,starA,gridChain,marg] using congrFun h (.inl i)
  · intro j
    simpa [Fintype.sum_sum_type,starB,gridChain,marg] using congrFun h (.inr j)
  · intro r; simp [Fintype.sum_sum_type,starC,gridChain]

end
end Harborth.BasePaper.Spoke
