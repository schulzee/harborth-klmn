import TenWeightRoots
import TenColumnBase
import TenSquareRows

/-! Interpolate H and B on the common column. The two additional row
moments reduce the quotient box to width three. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke.Seven Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] (D : Data K 9 10) (J : Arr K)

omit [CharP K 2] in
lemma common_high (fit : Fits D J) (final : Final J)
    (T : Finset Col) (ht : T.card ≤ 2)
    (z : ∀ i ∉ T, ∀ s y, eval J (D.u i) s (D.u i) y = 0)
    (e : Fin 6) (he : 4 ≤ e.val) : ∀ u y, rowStrip J e.val u u y = 0 := by
  apply common_strip D J T ht z e
  intro i j k l ne eq
  have := (final i j k l ne).1 (by omega)
  have := (fit.cap i j k l ne).2.2.2
  omega

omit [CharP K 2] in
lemma weight_narrow (F : Tri K 9) (sym : Tri.Sym F) (w : Tri.Width 5 F)
    (u : K) (fac : ∀ s y, eval J u s u y = (s+y) * Tri.value F s y)
    (h : ∀ y, rowStrip J 5 u u y = 0) (b : ∀ y, rowStrip J 4 u u y = 0) :
    SixColumn.Box D.x (fun i j => Tri.value F (D.x i) (D.x j)) 3 := by
  have single (j : Row) : SixColumn.Bound D.x
      (fun i => Tri.value F (D.x i) (D.x j)) 3 := by
    let f := fun i => Tri.value F (D.x i) (D.x j)
    have start := (tri_box D.hx sym w).2 j
    have next (k : ℕ) (hk : 3 ≤ k) (hi : k ≤ 4)
        (prev : SixColumn.M D.x (SixColumn.wt D.x) f k = 0) :
        SixColumn.M D.x (SixColumn.wt D.x) f (k+1) = 0 := by
      have strip : (∑ i, lagrangeWeight D.x i * D.x i ^ k * eval J u (D.x i) u (D.x j)) = 0 := by
        rcases (show k = 3 ∨ k = 4 by omega) with rfl|rfl
        · rw [Square.row_top,h]
        · rw [Square.row_next,b,h,mul_zero,add_zero]
      conv_lhs => rw [← add_zero (SixColumn.M _ _ _ _),← mul_zero (D.x j),← prev]
      rw [← strip]
      simp only [SixColumn.M,SixColumn.wt,f,fac,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    have s4 := next 3 le_rfl (by decide) (start 3 (by decide))
    intro k hk
    rcases (show k ≤ 3 ∨ k = 4 ∨ k = 5 by omega) with h|rfl|rfl
    · exact start k (by omega)
    · exact s4
    · exact next 4 (by decide) le_rfl s4
  exact ⟨fun i => by simp_rw [Tri.swap sym (D.x i)]; exact single i,single⟩

lemma column_detector (R : Tournament Row) (ind : SixColumn.Independent D.x) (F : Tri K 9)
    (sym : Tri.Sym F) (small : SixColumn.Box D.x (fun i j => Tri.value F (D.x i) (D.x j)) 3)
    (low : ∀ p q, p ≤ 2 → q ≤ 2 → response R D.x (Tri.value F) p q = 0) : F = 0 := by
  have z := SixColumn.symmetric_square D.hx ind (entry_tour R) (by decide) small
    (fun i j => Tri.swap sym _ _) (by
      intro p q hp hq
      rw [← low p q (by omega) (by omega)]
      simp only [response,SixColumn.evenResponse,SixColumn.response,SixColumn.MM,
        SixColumn.M,entry,lagWt_eq_lagrangeWeight,SixColumn.wt,mul_sum,sum_mul,
        CharTwo.sub_eq_add]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  exact tri_zero D.hx (fun i j => congrFun (congrFun z i) j)

#print axioms weight_narrow
#print axioms column_detector
end
end Harborth.EvenStage.Ten
