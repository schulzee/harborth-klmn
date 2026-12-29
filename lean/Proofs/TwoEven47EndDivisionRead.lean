import TwoEven47EndDivisionHalf
import TwoEven47DivisionMove

/-! R95 (8.11). Read the completion at any allowed split. -/
namespace Harborth.TwoEven47.Inject.Division
open MvPolynomial Finset
open Harborth.Even47 (B1 K A s u weight velocity)
open Harborth.Even47.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000
variable {H : Ready G T J}

lemma read_split (H : Regular G T) (r : ℕ) (hf : f ∈ span a b (outer a b))
    (hg : g ∈ central a b) (he : py 0 f = py 0 (X 3 * g)) :
    M G (xi * shift T r * f) = test G T r g := by
  have d : eta ∣ f + X 3 * g := by
    have e := dvd_add (py_dvd f) (py_dvd (X 3 * g))
    rwa [he,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at e
  have h := split_free H r (Submodule.add_mem _ hf (outer_t hg)) d
  rw [mul_add,map_add,CharTwo.add_eq_zero] at h
  rw [h,test]
  exact congrArg (M G) (by ac_rfl)

def coeffTest (G : B1 a b) (T : Tail a b) (r i : ℕ) :=
  test G T r (coeffs T i + rev (coeffs T i))

lemma read_alt (H : Regular G T) (r i : ℕ) (hf : f ∈ span a b (outer a b))
    (he : py 0 f = py 0 (totalD T i)) :
    M G (xi * shift T r * alt f) = coeffTest G T r i := by
  have k := coeff_central H i
  unfold coeffTest
  refine read_split H r (outer_alt hf) (Submodule.add_mem _ k (span_rev k (by intros;omega))) ?_
  rw [alt,map_add,py_rho,he,totalD,mul_add,map_add,← py_y _ (rev _),py_rev_y,py_y _ (coeffs _ _)]

lemma patch_move (h : ∀ k < i, Valid H k)
    (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) (r : ℕ) :
    M G (shift T r * patch H i) = M G (xi * shift T (r+1) * patch H i) := by
  have k := move H.toRegular r _ (lower_mem (patch_mem (H:=H) (i:=i) h))
  rw [← alt,patch_alt hs hd] at k
  exact k

lemma column_step (v : Valid H i) (k : ℕ) :
    col G (term H i * totalY T k) =
      col G (term H i * (xi * totalY T (k+1))) + coeffTest G T (i+1) k := by
  have m : totalD T k ∈ span a b (outer a b) := outer_t (coeff_central H.toRegular k)
  rw [mul_comm,← col_py G (totalY T k),totalY_step H.toRegular 0,← py_xi,add_mul,map_add,
    col_py,col_py,mul_comm (totalD T _),col_read v m,add_comm,mul_comm (xi * _)]
  have l := move H.toRegular i _ m
  rw [← alt] at l
  rw [l,read_alt H.toRegular _ _ m rfl]

#print axioms column_step
#print axioms patch_move
end
end Harborth.TwoEven47.Inject.Division
