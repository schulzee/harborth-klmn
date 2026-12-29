import FourColumnDescentShape
namespace Harborth.FourColumn
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole Harborth.EvenStage Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a n : ℕ}
  {u : Fin 4 → K} {s : Fin n → K} {J : Tensor K a 2} {R : Pairing K n 4} {k : Fin 4}

def Sym (s : Fin n → K) (u : Fin 4 → K) (J : Tensor K a 2) :=
  ∀ r i t j, atGrid s u J r i t j = atGrid s u J t j r i
def Cross (s : Fin n → K) (u : Fin 4 → K) (R : Pairing K n 4) (J : Tensor K a 2) :=
  ∀ r i t j, r ≠ t → i ≠ j → R r i t j ≠ 0 → atGrid s u J r i t j = 0

lemma divide (hu : Function.Injective u) (h : Low J)
    (z : ∀ i, sample J (u i) (u i) = 0) (x y : K) :
    sample J x y = (x+y) • sample (next J) x y := by
  let c : Fin 3 → Box K a := ![J 0 0,J 0 1 + J 1 0,J 0 2 + J 1 1 + J 2 0]
  have e := series_inj hu (m := 3) (by decide) (c := c) (by
    intro i
    rw [← z i,expand J h]
    simp [series,c,Fin.sum_univ_succ,smul_add,pow_two]; abel)
  have e0 : J 0 0 = 0 := e 0
  have e1 : J 0 1 = J 1 0 := by
    have eq : J 0 1 + J 1 0 = 0 := e 1
    funext i j; exact CharTwo.add_eq_zero.mp (congrFun (congrFun eq i) j)
  have e2 : J 1 1 = J 0 2 + J 2 0 := by
    have eq : J 0 2 + J 1 1 + J 2 0 = 0 := e 2
    rw [add_comm (J 0 2),add_assoc] at eq
    funext i j; exact CharTwo.add_eq_zero.mp (congrFun (congrFun eq i) j)
  rw [expand J h,expand_next,e0,e1,e2]
  funext i j
  simp only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]; ring

omit [CharP K 2] in
lemma mean_zero (s : Fin n → K) (hu : Function.Injective u) (J : Tensor K a 2)
    (r t : Fin n) (i : Fin 4) :
    ∑ j, lagrangeWeight u j * atGrid s u J r j t i = 0 := by
  have e := extract (d := 2) hu J (u i) (r := 0) (by decide)
  rw [if_neg (by decide)] at e
  simpa only [atGrid,wt,pow_zero,mul_one,map_sum,map_smul,smul_eq_mul,map_zero]
    using congrArg (ev a (s r) (s t)) e

lemma sym_next (hu : Function.Injective u) (h : Low J)
    (z : ∀ i, sample J (u i) (u i) = 0) (sym : Sym s u J) : Sym s u (next J) := by
  have off (r i t j) (ne : i ≠ j) :
      atGrid s u (next J) r i t j = atGrid s u (next J) t j r i := by
    have e := sym r i t j
    simp only [atGrid,divide hu h z,map_smul,smul_eq_mul,add_comm (u j) (u i)] at e
    exact mul_left_cancel₀ (show u i + u j ≠ 0 from fun f => ne (hu (CharTwo.add_eq_zero.mp f))) e
  intro r i t j
  by_cases ne : i = j
  · subst j
    let T := fun x y => next J y x
    have eq := (mean_zero s hu (next J) r t i).trans (mean_zero s hu T t r i).symm
    unfold atGrid at eq
    simp_rw [show ∀ j, sample T (u j) (u i) = sample (next J) (u i) (u j) from
      fun j => (sample_flip (next J) _ _).symm] at eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at eq
    apply mul_left_cancel₀ (lagrangeWeight_ne_zero hu i)
    exact add_right_cancel (eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj =>
      congrArg (lagrangeWeight u j * ·) (off r j t i (Finset.mem_erase.mp hj).1).symm)))
  exact off r i t j ne

lemma cross_next (hu : Function.Injective u) (h : Low J)
    (z : ∀ i, sample J (u i) (u i) = 0) (c : Cross s u R J) : Cross s u R (next J) := by
  intro r i t j rt ij ne
  have e := c r i t j rt ij ne
  rw [atGrid,divide hu h z,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (fun f => ij (hu (CharTwo.add_eq_zero.mp f)))

omit [CharP K 2] in
lemma step2_next (z : Step2 a s u R k (topH s J) (midJ s u J)) :
    Step2 a s u R k (topH s (next J)) (midJ s u (next J)) := by
  constructor
  · intros; simp [L,topH,next]
  intro q e h hq he hh
  rw [show midJ s u (next J) = fun r _ t => topH s J r t by funext r i t; simp [midJ,next,topH]]
  exact z.1 q e h (by omega) he hh
end
end Harborth.FourColumn
