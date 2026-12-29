import TenSecondExchange
import TenColumnBase
import TenRowDouble
namespace Harborth.EvenStage.Ten.Second
open Harborth.Paper1 Harborth.Paper2 OrderOne.Shift Finset
open Harborth.BasePaper.Spoke.Extract (extendTri ext_sym ext_bound ext_value ext_apply)
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K} {P : Pairing K 9 10}
set_option maxHeartbeats 1200000

def rowTrace (B : Arr K) (s : K) : Tri K 7 := fun i j =>
  ∑ e, ∑ h, B i j e h * s ^ e.val * s ^ h.val

lemma rowTrace_eval (B : Arr K) (s u v : K) :
    Tri.value (extendTri 10 (rowTrace B s)) u v = eval B u s v s := by
  rw [ext_value (by decide)]
  simp only [rowTrace,Tri.value,eval,OrderOne.Shift.val,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma rowTrace_sym (sy : ∀ i j k l, B i j k l = B j i l k) (s : K) :
    Tri.Sym (rowTrace B s) := by
  intro i j
  unfold rowTrace
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [sy i j l k]; ring

lemma rowTrace_bound (cap : ∀ i j k l, B i j k l ≠ 0 → i.val+j.val ≤ 8) (s : K) :
    Tri.Bound (extendTri 10 (rowTrace B s)) := by
  apply ext_bound
  intro i j ne
  by_contra bad
  apply ne
  refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  have eq : B i j k l = 0 := by by_contra h; have := cap _ _ _ _ h; omega
  rw [eq,zero_mul,zero_mul]

variable [CharP K 2]

theorem basic (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    (hl : D.lift = lift D.matrix P) (ind : D.JointIndependent)
    (f : Fits D J) (div : Divided J B)
    (sy : ∀ i j k l, B i j k l = B j i l k) (cap : NextCap B)
    (test : FirstTests D J) : Basic D B := by
  refine ⟨fun i j k l h => ?_,⟨sy,?_⟩,cross_next f div⟩
  · have := cap _ _ _ _ h
    unfold Cap
    omega
  intro i k
  let G : Tri K 6 := fun e h => B i i e h
  have sg : Tri.Sym G := fun e h => sy i i e h
  have bg : Tri.Bound (extendTri 9 G) := by
    apply ext_bound
    intro e h ne
    have := cap i i e h ne
    omega
  change G k k = 0
  rw [← ext_apply (show 6 ≤ 9 by decide) G k k]
  apply Tri.diagonal_coeff D.hx (ext_sym sg) (Harborth.PoleCoefficients.ordered 9)
  apply Tri.diagonal_polynomial D.hx (by decide) bg
  intro a
  rw [ext_value (by decide)]
  change rowTrace B (D.x a) i i = 0
  rw [← ext_apply (show 7 ≤ 10 by decide) (rowTrace B (D.x a)) i i]
  have sb := ext_sym (n:=10) (rowTrace_sym sy (D.x a))
  apply Tri.diagonal_coeff D.hu sb (D.tournaments adj a)
  have bd := rowTrace_bound (B:=B) (fun p q e h ne => by have := cap p q e h ne; omega) (D.x a)
  refine Tri.alternating (d:=5) D.hu (by decide) (fun j =>
    joint_columns ind (fun i => if j = i then 1 else 0)) sb bd (D.tournaments adj a) ?_
  intro p h
  rw [show Tri.value (extendTri 10 (rowTrace B (D.x a))) = _ from
    funext fun u => funext (rowTrace_eval B (D.x a) u)]
  exact response_eq_zero ho adj hp hl f div sy cap test a p h

#print axioms basic
end
end Harborth.EvenStage.Ten.Second
