import SevenDivideDetector
import CubicMomentDefs

/-! Section 6. The coefficient of u⁴ together with the four outer tests
separates the symmetric quartics in the kernel of the interior tests. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset Seven
noncomputable section
variable {K : Type} [Field K] [CharP K 2]
set_option maxHeartbeats 1200000

lemma detector_zero {u : Fin 8 → K} (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (T : Tournament (Fin 8)) {k : Tri K 8} (s : Tri.Sym k)
    (cap : ∀ i j, k i j ≠ 0 → i.val+j.val ≤ 4)
    (z : ∀ p ≤ 3, ∀ q ≤ 3, test u T k p q = 0) (top : k 4 0 = 0)
    (high : ∀ q : Fin 4, test u T k 4 q.val = 0) : k = 0 := by
  have first (i j) (ne : k i j ≠ 0) : i.val < 4 := by
    have h := cap i j ne
    by_contra bad
    exact ne (by rw [show i = 4 from Fin.ext (by change i.val = 4; omega),
      show j = 0 from Fin.ext (by change j.val = 0; omega),top])
  have box : Tri.Width 4 k := fun i j ne =>
    ⟨first i j ne,first j i (by rwa [s j i])⟩
  let B := fun i j => (u i + u j) * Tri.value k (u i) (u j)
  have eq : SixColumn.value u (fun i j => entry K T i j * u i * B i j ^ 2) =
      ∑ p, ∑ q, k p q * test u T k (p.val+1) q.val := by
    simp only [test,response,mul_sum]
    rw [← Tri.interchange]
    simp only [SixColumn.value,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [B,entry,CharTwo.sub_eq_add,lagWt_eq_lagrangeWeight,SixColumn.wt]
    rw [sq]
    conv => lhs; rhs; rhs; rhs; rhs; rhs; unfold Tri.value
    simp only [mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [pow_succ]; ring
  have zero : SixColumn.value u (fun i j => entry K T i j * u i * B i j ^ 2) = 0 := by
    rw [eq]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    by_cases ne : k p q = 0
    · simp [ne]
    obtain ⟨hp,hq⟩ := box p q ne
    by_cases h : p.val+1 ≤ 3
    · rw [z _ h _ (by omega),mul_zero]
    rw [show p.val+1 = 4 by omega,high ⟨q.val,hq⟩,mul_zero]
  exact quotient_zero hu ind T s box (by decide) fun p q hp hq =>
    SixColumn.square_response hu ind (entry_tour T) (B:=B) zero p q (by omega) (by omega)

#print axioms detector_zero
end
end Harborth.BasePaper.Spoke.Cubic
