import PencilStarRankEndpoints
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

namespace Data
variable (A : Data K I p p) [CharP K 2]

omit [CharP K 2] in
lemma halves (hp : 0 < p) (r : I) : A.shift r p ≠ r := by
  intro e
  have h := A.dist_shift r (k:=p) (by omega)
  rw [e,dist_self] at h
  omega

omit [CharP K 2] in
lemma two_terms {i j : I} (h : i ≠ j) (u : I → K)
    (off : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∑ k, u k = u i + u j := by
  rw [← add_sum_erase univ u (mem_univ i)]
  rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨h.symm,mem_univ _⟩)]
  exact fun k hk ne => off k (mem_erase.mp hk).1 ne

theorem opposite (hp : 0 < p) (z : Tensor K p) (hz : A.Kernel z) (r : I) :
    A.w r * A.entry z r r = A.w (A.shift r p) * A.entry z (A.shift r p) (A.shift r p) := by
  let t := A.shift r p
  have ht : A.dist r t = p := A.dist_shift r (by omega)
  have ne : r ≠ t := (A.halves hp r).symm
  obtain ⟨f,hf⟩ := A.window hp r
  have size := A.card_band r (fun k => 0 < k ∧ k < p) (Ico 1 p)
    (by intro k _ h; exact mem_Ico.mpr h)
  rw [Nat.card_Ico] at size
  obtain ⟨g,hg⟩ := roots A.inj (size.trans_lt (show p-1 < p by omega))
  simp only [mem_filter,mem_univ,true_and] at hg
  have parts (k : I) (nr : k ≠ r) (nt : k ≠ t) :
      evalV g (A.x k) = 0 ∨ p < A.dist r k := by
    have x := mt (A.dist_zero r k).mp nr
    have y := (A.dist_inj r).ne nt
    rw [hg]; omega
  have b := A.prod_sum f g
  rw [two_terms ne _ (by
      intro k nr nt
      rcases parts k nr nt with e|e
      · rw [e,mul_zero]
      · rw [(hf k).mpr e,zero_mul]),CharTwo.add_eq_zero] at b
  have a := A.orth z hz r f g
  rw [two_terms ne _ (by
      intro k nr nt
      rcases parts k nr nt with e|e
      · simp [test,e]
      · rw [A.finish z hf e.le,(hf k).mpr e,zero_mul,mul_zero]),
    A.start,A.finish z hf ht.ge,CharTwo.add_eq_zero] at a
  have nz : A.test f r * evalV g (A.x r) ≠ 0 :=
    mul_ne_zero (by simp [hf]) (by simp [hg])
  apply mul_left_cancel₀ nz
  calc
    _ = A.test g r * (A.test f r * A.entry z r r) := by unfold test; ring
    _ = A.test g t * (A.test f t * A.entry z t t) := a
    _ = A.test f t * evalV g (A.x t) * (A.w t * A.entry z t t) := by unfold test; ring
    _ = _ := by rw [← b]

end Data
end
end Harborth.BasePaper.Pencil.Star
