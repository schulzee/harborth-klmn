import TenRowWeight
import TenRowMultiplier
import TenWeightedRows
import TenLow
import TenXexpand
import TenXzero
import TenRowDouble
namespace Harborth.EvenStage.Ten.RowLift
open Harborth.Paper1 Harborth.Paper2 Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] [CharP K 2] (D : Data K 9 10) {J : Arr K} (r : Row) (t : Col)
    (adj : Adjacency D.matrix) (ind : D.JointIndependent)
    (ng : NoG J) (tr : Data.RowTrace (a:=4) (d:=5) (G D r t) adj (eval J))
set_option maxHeartbeats 1200000

def double (J : Arr K) (Q : Row → Tri K 10) :=
  ∀ i, Tri.Sym (Q i) ∧ Tri.Width 4 (Q i) ∧
    ∀ u v, eval J u (D.x i) v (D.x i) = (u+v)^2 * Tri.value (Q i) u v

def tests (J : Arr K) :=
  ∀ F : Row → K → K → K,
    (∀ i u v, eval J u (D.x i) v (D.x i) = (u+v)*F i u v) →
    ∀ i p q, p ≤ 3 → q ≤ 3 → response (D.tournaments adj i) D.u (F i) p q = 0

include ng tr ind in
lemma get_double (fit : Basic (G D r t) J) : ∃ Q, double D J Q := by
  have first := fun i => fit.row_bound (b:=5) (fun f g e l ne =>
    by by_contra bad; exact ne (ng f g e l (by omega))) (D.x i)
  have qq := first
  unfold Tri.Quot at first
  choose F _ _ _ fac using first
  have diag := low_Z_diag (G D r t) adj tr (fun a => Tri.value (F a)) fac
  choose Q sy _ width sq using fun i =>
    row_double D.hu (joint_columns ind) (D.tournaments adj i) (qq i) (fac i) (diag i)
  exact ⟨Q,fun i => ⟨sy i,width i,sq i⟩⟩

def f (Q : Row → Tri K 10) (a : Row) (x y : K) := (x+y)*Tri.value (Q a) x y

omit [CharP K 2] in
lemma double.fac {Q : Row → Tri K 10} (h : double D J Q) :
    ∀ i u v, eval J u (D.x i) v (D.x i) = (u+v)*f Q i u v := by
  intro i u v
  rw [(h i).2.2,f,pow_two,mul_assoc]

include ng in
lemma local_eq {Q : Row → Tri K 10} (h : double D J Q) (low : tests D adj J)
    (A : K → K) (M : K → K → K → K) (hm : ∀ s v, M s v s = colStrip J 5 s v s) :
    (∑ a, lagrangeWeight D.x a ^ 2 * A (D.x a) * localSq D.u (D.tournaments adj a) (Q a)) =
      lhs D adj (f Q) (fun s v y => A y * M s v y) := by
  simp only [lhs,LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_congr rfl fun a _ => ?_
  rw [row_multiplier D J ng a _ (Q a) (h a).2.1 (h a).2.2 (low _ (double.fac D h) a)]
  simp only [probe,f,LinearMap.coe_mk,AddHom.coe_mk,hm,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end Harborth.EvenStage.Ten.RowLift
