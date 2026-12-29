import PencilStarRankFold
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

namespace Data
variable (A : Data K I p q)

lemma start (z : Tensor K q) (r : I) (f : Fin p → K) :
    A.H z r f r = A.test f r * A.entry z r r := by
  unfold H
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · simp [folded]
  · intro i _ ne; simp [folded,ne]

variable [CharP K 2]
lemma finish (z : Tensor K q) {r j : I} {f : Fin p → K}
    (hf : ∀ i, A.test f i = 0 ↔ q < A.dist r i) (hj : q ≤ A.dist r j) :
    A.H z r f j = A.test f j * A.entry z j j := by
  calc
    _ = ∑ i, (A.test f i * A.sym z i j +
        if i = j then A.test f i * A.entry z i i else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases e : i = j
      · subst j; simp [folded,sym,CharTwo.add_self_eq_zero]
      have ne : A.dist r i ≠ A.dist r j := (A.dist_inj r).ne e
      by_cases h : A.dist r i < A.dist r j
      · simp [folded,e,h]
      · simp [e,(hf i).mpr (by omega)]
    _ = _ := by rw [sum_add_distrib,sym_sum]; simp

lemma odd_zero (eq : p = q+1) (z : Tensor K q) (hz : A.Kernel z) (r : I) :
    A.entry z r r = 0 := by
  obtain ⟨f,hf⟩ := A.window (by omega) r
  have size := A.card_band r (fun k => k ≤ q) (range (q+1)) (by simp)
  rw [card_range,← eq] at size
  have zero := A.short_support _ size (u:= A.H z r f) (by
    intro i hi
    simp at hi
    rw [A.finish z hf hi.le,(hf i).mpr hi,zero_mul]) (A.orth z hz r f)
  have x := zero r
  rw [start] at x
  exact (mul_eq_zero.mp x).resolve_left (by simp [hf])

lemma zeroH (hpq : q ≤ p+1) (z : Tensor K q) (hz : A.Kernel z) (diag : ∀ i, A.entry z i i = 0)
    {r : I} {f : Fin p → K} (hf : ∀ i, A.test f i = 0 ↔ q < A.dist r i) :
    ∀ j, A.H z r f j = 0 := by
  have size := A.card_band r (fun k => 0 < k ∧ k < q) (Ico 1 q)
    (by intro k _ h; exact mem_Ico.mpr h)
  rw [Nat.card_Ico] at size
  apply A.short_support _ (size.trans (show q-1 ≤ p by omega)) _ (A.orth z hz r f)
  intro j hj
  by_cases e : j = r
  · subst j; rw [start,diag,mul_zero]
  have ne := mt (A.dist_zero r j).mp e
  simp only [mem_filter,mem_univ,true_and] at hj
  rw [A.finish z hf (by omega),diag,mul_zero]

end Data
end
end Harborth.BasePaper.Pencil.Star
