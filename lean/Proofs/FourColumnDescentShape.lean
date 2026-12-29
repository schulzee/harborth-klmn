import FourColumnDescentDefs
import SpokeNoPoleSample

namespace Harborth.FourColumn
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}

def topH (s : Fin n → K) (J : Tensor K a 2) (r t : Fin n) :=
  ev _ (s r) (s t) (J 2 0)
def midJ (s : Fin n → K) (u : Fin 4 → K) (J : Tensor K a 2)
    (r : Fin n) (j : Fin 4) (t : Fin n) :=
  ev _ (s r) (s t) (J 1 0) + u j * ev _ (s r) (s t) (J 1 1)

def Low (J : Tensor K a 2) := ∀ i j, 2 < i.val+j.val → J i j = 0

def atGrid (s : Fin n → K) (u : Fin 4 → K) (J : Tensor K a 2)
    (r : Fin n) (i : Fin 4) (t : Fin n) (j : Fin 4) :=
  ev _ (s r) (s t) (sample J (u i) (u j))

def next (J : Tensor K a 2) : Tensor K a 2 :=
  ![![J 1 0,J 0 2,0],![J 2 0,0,0],![0,0,0]]

lemma next_low (J : Tensor K a 2) : Low (next J) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | simp at h

lemma expand (J : Tensor K a 2) (h : Low J) (x y : K) :
    sample J x y = J 0 0 + y • J 0 1 + y^2 • J 0 2 +
      x • J 1 0 + (x*y) • J 1 1 + x^2 • J 2 0 := by
  simp [sample,Fin.sum_univ_succ,h 1 2 (by decide),h 2 1 (by decide),h 2 2 (by decide)]
  abel

lemma expand_next (J : Tensor K a 2) (x y : K) :
    sample (next J) x y = J 1 0 + y • J 0 2 + x • J 2 0 := by
  rw [expand _ (next_low J)]
  simp [next]

lemma next_diag (J : Tensor K a 2) (s : Fin n → K)
    (d : ∀ i j r, ev _ (s r) (s r) (J i j) = 0) :
    ∀ i j r, ev _ (s r) (s r) (next J i j) = 0 := by
  intro i j r
  fin_cases i <;> fin_cases j <;> simp [next,d]
end
end Harborth.FourColumn
