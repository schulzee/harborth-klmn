import OddTwoStarEndpoint
import OddTwoStarKey
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
set_option maxHeartbeats 1600000

open Harborth.EvenScalar.Grid.Odd
variable (D : Data K (2*a+1) (2*d)) (c : Fin (2*d)) (J : Arr K a d)

def sqsum (P : K → K → K → K) (b m h : ℕ) :=
  Hsum D c (fun s v y => (s+y) * P s v y ^ 2 * s^(2*b) * v^m * y^(2*h))

lemma sq_zero (f : Fin (d+2)) (b m h : ℕ)
    (z : ∀ j e l, J f j e l ≠ 0 →
      U D c (col J f) (e.val+2*b) (j.val+m) (l.val+2*h) = 0) :
    sqsum D c (col J f) b m h = 0 := by
  let P := col J f
  let T : (K → K → K → K) →ₗ[K] K := {
    toFun := fun W => Hsum D c (fun s v y =>
      (s+y)*P s v y*W s v y*s^(2*b)*v^m*y^(2*h))
    map_add' := by intros; simp [Hsum,mul_add,add_mul,sum_add_distrib]
    map_smul' := by
      intro r W
      simp only [Hsum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring }
  have eq : P = ∑ j, ∑ e, ∑ l, J f j e l •
      (fun s v y : K => s^e.val * v^j.val * y^l.val) := by
    funext s v y
    simp only [P,col,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have ep : sqsum D c P b m h = T P := by
    simp only [sqsum,T,LinearMap.coe_mk,AddHom.coe_mk]
    congr 1; funext s v y; ring
  rw [ep,eq]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine sum_eq_zero fun j _ => sum_eq_zero fun e _ => sum_eq_zero fun l _ => ?_
  by_cases nz : J f j e l = 0
  · rw [nz,zero_mul]
  apply mul_eq_zero_of_right
  rw [← z j e l nz]
  simp only [T,U,LinearMap.coe_mk,AddHom.coe_mk,P]
  congr 1; funext s v y; ring

def grid (ha : 3 ≤ a) (hd : 3 ≤ d) : Harborth.EvenScalar.Grid K (2*a+1) (2*d) :=
  ⟨D.x,D.u,D.hx,D.hu,by omega,by omega⟩

def mask := fun p q j => D.matrix p c q j

lemma from_H (ha : 3 ≤ a) (hd : 3 ≤ d) (P : K → K → K → K) :
    (grid D ha hd).H (mask D c) P = Hsum D c P := by
  unfold Harborth.EvenScalar.Grid.H Hsum
  rw [sum_comm]
  rfl

def extra (d t : ℕ) := if t < d then 0 else 2*(t-d)+1

variable [CharP K 2]

lemma grow (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : D.JointIndependent)
    (f : Fin (d+2)) (k t l : ℕ)
    (z : ∀ j e w, J f j e w ≠ 0 → ∀ h ≤ l-a+1,
      U D c (col J f) (e.val+2*(k-(a-1))) (j.val+extra d t) (w.val+2*h) = 0) :
    U D c (col J f) k t l = 0 := by
  let b := k-(a-1)
  let h := l-a
  let e := min k (a-1)
  let w := min l a
  let P := col J f
  let Q := fun s v y => P s v y * s^b
  let G := grid D ha hd
  have ih : Independent G := ind
  have bit : Binary (mask D c) := by
    intro p q j
    unfold mask Data.matrix
    split <;> simp
  have eb : e+b=k := by unfold e b; omega
  have wh : w+h=l := by unfold w h; omega
  have le : e < a := by unfold e; omega
  have lw : w ≤ a := min_le_right _ _
  have base (r) (hr : r ≤ h+1) : sqsum D c P b (extra d t) r = 0 :=
    sq_zero D c J f b _ r (fun j n m nz => z j n m nz r hr)
  have hz : bracket G (mask D c) Q e t (w+h) = 0 := by
    by_cases ht : t < d
    · have one (r) (hr : r ≤ h+1) : Square G (mask D c) (times Q 0 r) := by
        unfold Square G
        rw [from_H,← base r hr]
        unfold sqsum
        congr 1; funext s v y
        simp only [times,Q,extra,if_pos ht]; ring
      exact shift_bracket G (mask D c) ih bit (one h (by omega)) (one (h+1) le_rfl) le ht lw
    · have one (r) (hr : r ≤ h+1) : EdgeSquare G (mask D c) (times Q (t-d) r) := by
        unfold EdgeSquare G
        rw [from_H,← base r hr]
        unfold sqsum
        congr 1; funext s v y
        simp only [times,Q,extra,if_neg ht]; ring
      have x := edge_bracket G (mask D c) ih bit (one h (by omega)) (one (h+1) le_rfl) le lw
      rwa [show d+(t-d)=t by omega] at x
  rw [← hz]
  unfold U bracket G
  rw [from_H,wh,← eb]
  congr 1; funext s v y
  unfold Q P
  ring

#print axioms grow
end
end Harborth.EvenStage.OddTwo.Star
