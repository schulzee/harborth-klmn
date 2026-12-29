import TenSquareCount
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

variable [CharP K 2] (x : Row → K) (T : Tournament Row) (F : Tri K 9)

lemma expand (Q : Tri K 9) (div : ∀ s y, Tri.value F s y = (s+y) * Tri.value Q s y) :
    localSq x T Q = ∑ a, ∑ b, Q a b * response T x (Tri.value F) (a.val+1) b.val := by
  have e : (fun s y => s * Tri.value Q s y) =
      ∑ a, ∑ b, Q a b • (fun s y : K => s^(a.val+1) * y^b.val) := by
    funext s y
    simp only [Tri.value,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  trans Harborth.BasePaper.Spoke.Seven.probe T x (Tri.value F) (fun s y => s * Tri.value Q s y)
  · simp only [localSq,Harborth.BasePaper.Spoke.Seven.probe,LinearMap.coe_mk,AddHom.coe_mk,div,CharTwo.sub_eq_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [e]; simp only [map_sum,map_smul,smul_eq_mul]; rfl

omit [CharP K 2] in
lemma reassemble (Q : Tri K 9) (a : Row) (k h : ℕ) :
    (∑ b, Q a b * response T x (Tri.value F) k (b.val+h)) =
    Harborth.BasePaper.Spoke.Seven.probe T x (Tri.value F) (fun s y => s^k * slice Q a y * y^h) := by
  have e : (fun s y => s^k * slice Q a y * y^h) =
      ∑ b, Q a b • (fun s y : K => s^k * y^(b.val+h)) := by
    funext s y
    simp only [slice,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul,pow_add]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]; simp only [map_sum,map_smul,smul_eq_mul]; rfl

variable (D : Data K 9 10) (J : Arr K)
lemma split (i : Col) (Q : Tri K 9) (wd : Tri.Width 4 Q) (sym : Tri.Sym Q)
    (hf : Tri.Sym F) (hb : Tri.Bound F)
    (fac : ∀ s y, eval J (D.u i) s (D.u i) y = (s+y) * Tri.value F s y)
    (div : ∀ s y, Tri.value F s y = (s+y) * Tri.value Q s y)
    (cap : ∀ f g e h, J f g e h ≠ 0 → e.val+h.val ≤ 6)
    (lo : ∀ p q, p ≤ 2 → q ≤ 2 → response T D.x (Tri.value F) p q = 0) :
    localSq D.x T Q =
      Harborth.BasePaper.Spoke.Seven.probe T D.x (Tri.value F)
        (fun s y => s^4 * rowStrip J 5 (D.u i) (D.u i) y * y^0) +
      Harborth.BasePaper.Spoke.Seven.probe T D.x (Tri.value F)
        (fun s y => s^3 * rowStrip J 4 (D.u i) (D.u i) y * y^0) +
      Harborth.BasePaper.Spoke.Seven.probe T D.x (Tri.value F)
        (fun s y => s^3 * rowStrip J 5 (D.u i) (D.u i) y * y^1) := by
  have eq (s y) : eval J (D.u i) s (D.u i) y = (s+y)^2 * Tri.value Q s y := by
    rw [fac,div]; ring
  rw [expand D.x T F Q div,count Q sym wd (cut D J i Q wd eq cap) _ lo
    (fun a b h => Tri.responses D.hx hf hb T (by omega))]
  simp only [top_slice D J i Q wd eq,second_slice D J i Q wd eq,← reassemble,Nat.add_zero]

end
end Harborth.EvenStage.Ten.Square

