import TenDefs
import SevenColumnDefs
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
    {P : Pairing K 9 10}
set_option maxHeartbeats 1800000

def Cap1 (B : Arr K) :=
  ∀ i j k l, B i j k l ≠ 0 → i.val ≤ 5 ∧ j.val ≤ 5 ∧ i.val+j.val ≤ 7 ∧
    k.val+l.val ≤ 6 ∧ i.val+l.val ≤ 5 ∧ k.val+j.val ≤ 5


lemma eval_box {c : ℕ} (h : ∀ i j k l, J i j k l ≠ 0 → i.val ≤ c) :
    eval J ∈ PoleCoefficients.Box 5 c := by
  have e : eval J = ∑ i, ∑ j, ∑ k, ∑ l, J i j k l •
      (mono i.val k.val j.val l.val : Func K) := by
    funext u s v y
    simp only [eval,OrderOne.Shift.val,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mono]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
  by_cases z : J i j k l = 0
  · rw [z,zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨_,_,_,_,h i j k l z,Nat.lt_succ_iff.mp k.isLt,rfl⟩

variable [CharP K 2]
lemma tiers_raw (F : Fits D J) : Tiers (a:=4) (d:=5) D 2 (eval J) := by
  intro c hc p q k l a b e h
  refine Eq.trans ?_ (F.keys c hc p q k l a b e h)
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply']
  congr 1
  funext u s v y
  simp only [Pi.mul_apply,mono,CharTwo.sub_eq_add]
  ring

lemma transport (F : Fits D J) (hp : Path P) (hl : D.lift = lift D.matrix P)
    {p q k l : ℕ} (a : p ≤ 5) (b : p+q ≤ 9) (c : k ≤ 1) (e : l ≤ 4) :
    raw D p q k l (eval J) = 0 := by
  have box : eval J ∈ PoleCoefficients.Box 5 6 :=
    eval_box (fun i _ _ _ _ => Nat.lt_succ_iff.mp i.isLt)
  induction p generalizing q with
  | zero => exact raw_small D hp hl box (by omega) (by omega)
  | succ p ih =>
    by_cases h : p+1 ≤ 2
    · exact raw_small D hp hl box (by omega) (by omega)
    have hz := shift D (eval J) p q k l
    rw [tiers_raw F (5-(p+1)) (by omega) p q k l (by omega) (by omega)
      (by omega) (by omega), ih (q:=q+1) (by omega) (by omega), sub_zero] at hz
    exact hz

lemma transport_next (F : Fits D J) (hp : Path P) (hl : D.lift = lift D.matrix P)
    (cap : Cap1 B) (div : ∀ u s v y, eval J u s v y = (u-v)*eval B u s v y)
    (p q k l : ℕ) (a : p ≤ 5) (b : p+q ≤ 9) (c : k ≤ 1) (e : l ≤ 4) :
    raw D p q k l (eval B) = 0 := by
  have box := eval_box (J:=B) (c:=5) (fun i j k l ne => (cap i j k l ne).1)
  have eq : (fun u s v y => (u-v)*eval B u s v y) = eval J := by
    funext u s v y; exact (div _ _ _ _).symm
  induction p generalizing q with
  | zero => exact raw_small D hp hl box (by omega) (by omega)
  | succ p ih =>
    have hz := shift D (eval B) p q k l
    rw [eq,transport F hp hl (by omega) (by omega) c e,
      ih (q+1) (by omega) (by omega), sub_zero] at hz
    exact hz
end
end Harborth.EvenStage.Ten
