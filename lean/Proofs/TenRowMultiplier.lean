import TenRowRoots
import SevenFirstMultiplier
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke.Seven Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2]

lemma row_multiplier (D : Data K 9 10) (J : Arr K) (ng : NoG J)
    (a : Row) (T : Tournament Col) (Q : Tri K 10) (width : Tri.Width 4 Q)
    (sq : ∀ u v, eval J u (D.x a) v (D.x a) = (u+v)^2 * Tri.value Q u v)
    (low : ∀ p q, p ≤ 3 → q ≤ 3 →
      response T D.u (fun x y => (x+y)*Tri.value Q x y) p q = 0) :
    localSq D.u T Q = probe T D.u (fun x y => (x+y)*Tri.value Q x y)
      (fun x y => x^4*colStrip J 5 (D.x a) y (D.x a)) := by
  have e : proj (d:=5) D.u (Tri.value Q) =
      (fun x y => x^4*colStrip J 5 (D.x a) y (D.x a)) := by
    funext x y
    rw [← row_col_five D J ng]
    simp only [proj,LinearMap.coe_mk,AddHom.coe_mk,sq]
  have h := multiplier (d:=5) D.hu T (fun x y => (x+y)*Tri.value Q x y) Q width
    (fun p q hp hq => low p q (by omega) (by omega))
  rw [e] at h
  refine Eq.trans ?_ h
  simp only [localSq,probe,timesU,LinearMap.coe_mk,AddHom.coe_mk,CharTwo.sub_eq_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

#print axioms row_multiplier
end
end Harborth.EvenStage.Ten
