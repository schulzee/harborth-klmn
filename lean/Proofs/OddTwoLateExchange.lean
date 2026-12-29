import OddTwoLateDefs
import EvenStageDiagPath

namespace Harborth.EvenStage.OddTwo.Late
open Finset
open OrderOne (diagTest)
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J B : Arr K a d}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
set_option maxHeartbeats 1600000

lemma exchange_diag (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (c : cap (i+1) B) {p k l : ℕ} (hp : p < d) (hk : k ≤ a) (hl : l ≤ a) :
    D.defect (root r t) (diagTest (eval B) p k l) = 0 := by
  let M (f g e h : ℕ) : Func K :=
    mono (f+p+1) (e+k) (g+p) (h+l) + mono (f+p) (e+k) (g+p+1) (h+l)
  have eq : diagTest (eval B) p k l =
      ∑ f, ∑ g, ∑ e, ∑ h, B f g e h • M f.val g.val e.val h.val := by
    funext u s v y
    simp only [diagTest,eval,OrderOne.Shift.val,mul_sum,sum_mul,Finset.sum_apply,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,M,mono,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [eq]
  simp only [map_sum]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  by_cases z : B f g e h = 0
  · simp [z]
  have cp := c f g e h z
  simp only [bounds,Cap,Side] at cp
  unfold M
  rw [map_smul,map_add,
    D.defect_mono ho adj (path_root r t) (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj (path_root r t) (by omega) (by omega) (by omega) (by omega),
    zero_add,smul_zero]

lemma flip_diag (sy : sym B) (p k l : ℕ) :
    flip (diagTest (eval B) p k l) = diagTest (eval B) p l k := by
  funext u s v y
  have sw : eval B v y u s = eval B u s v y := by
    unfold eval OrderOne.Shift.val
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [sy]; ring
  simp only [flip,LinearMap.coe_mk,AddHom.coe_mk,diagTest,sw]
  ring

lemma equal_tests [CharP K 2] (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (c : cap (i+1) B) (sy : sym B) (dv : div J B) (sq : square (D.along (root r t)) J)
    (p k l : ℕ) (hp : p < d) (hk : k ≤ a) (hl : l ≤ a) (eq : k=l ∨ k=l+1) :
    D.quad D.matrix (diagTest (eval B) p k l) = 0 := by
  have z := exchange_diag D r t ho adj c hp hk hl
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    flip_diag sy,sub_eq_zero] at z
  rw [z]
  rcases eq with rfl | rfl
  · exact CharTwo.add_self_eq_zero _
  rw [← map_add]
  refine Eq.trans ?_ (sq p l l hp hl hl)
  unfold E
  change D.quad (lift D.matrix (root r t)) _ = D.quad (lift D.matrix (root r t)) _
  congr 1
  funext u s v y
  simp only [diagTest,Pi.add_apply,dv u s v y,pow_succ]
  ring

#print axioms equal_tests
end
end Harborth.EvenStage.OddTwo.Late
