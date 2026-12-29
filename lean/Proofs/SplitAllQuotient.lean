import SplitAllRankOne
import BalancedRadical
namespace Harborth.SplitAll.RankOne
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.Paper2.Balanced
open Finset Matrix Polynomial
noncomputable section
variable {K : Type} [Field K] {n a b : ℕ}
set_option maxHeartbeats 2200000

lemma product (A : Matrix (Fin a) (Fin b) K) (h : A.rank ≤ 1) :
    ∃ (v : Fin a → K) (w : Fin b → K), ∀ i j, A i j = v i*w j := by
  rw [rank_eq_finrank_span_cols] at h
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp h
  choose w hw using fun j => hv ⟨A.col j,Submodule.subset_span ⟨j,rfl⟩⟩
  refine ⟨v.val,w,fun i j => ?_⟩
  rw [mul_comm]
  exact (congrArg (fun x => x.val i) (hw j)).symm

def poly (v : Fin a → K) := ∑ i, C (v i) * X^i.val

lemma degree (v : Fin a → K) (ha : 0 < a) : (poly v).natDegree < a := by
  refine lt_of_le_of_lt (b:=a-1) ?_ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];omega)

theorem rank [CharP K 2] (T : Tournament (Fin n)) (x : Fin n → K)
    (hx : Function.Injective x) (ind : SixColumn.Independent x) (size : a+b+3=n)
    (P : K → K → K) (ne : P ≠ 0)
    (tests : ∀ r ≤ b, ∀ l ≤ a, response T x P r l = 0)
    (A : Matrix (Fin a) (Fin b) K)
    (fac : ∀ s t, P s t = (s+t) * ∑ i, ∑ j, A i j * s^i.val * t^j.val) : 2 ≤ A.rank := by
  have ha : 0 < a := by by_contra! h;have : a = 0 := by omega
                        subst a;exact ne (by funext s t;simp [fac])
  have hb : 0 < b := by by_contra! h;have : b = 0 := by omega
                        subst b;exact ne (by funext s t;simp [fac])
  by_contra! h
  obtain ⟨v,w,eq⟩ := product A (by omega)
  have e : P = fun s t => (s+t)*(poly v).eval s*(poly w).eval t := by
    funext s t
    rw [fac]
    simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eq,mul_sum,sum_mul]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e] at tests
  have z := no_rank_one (m:=b+1) (k:=a+1) T x hx ind (by omega)
    (poly v) (poly w) (by have := degree v ha;omega) (by have := degree w hb;omega)
    (fun r hr l hl => tests r (by omega) l (by omega))
  exact ne (by rw [e];funext s t;rcases z with z|z <;> simp [z])

theorem quotient (size : a+b+3=n) (T : Tournament (Fin n)) (P : F n → F n → F n)
    (box : Box (a+1) (b+1) P) (ne : P ≠ 0)
    (tests : ∀ r ≤ b, ∀ l ≤ a, response T (W n) P r l = 0) :
    ∃ A : Matrix (Fin a) (Fin b) (F n), 2 ≤ A.rank ∧
      ∀ s t, P s t = (s+t) * ∑ i, ∑ j, A i j * s^i.val * t^j.val := by
  let := charP_genField_zmod2 n
  have rad : Rad T a b P := by
    rintro g ⟨c,e⟩
    have eq : B T (W n) P g = ∑ p,c p * response T (W n) P p.2.val p.1.val := by
      simp only [B,e,response,CharTwo.sub_eq_add,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_eq_zero fun p _ => by rw [tests _ (by omega) _ (by omega),mul_zero]
  obtain ⟨Q,⟨c,eq⟩,fac⟩ := box.factor (genNodes_injective n _) (by omega) (diagonal size box rad)
  let A := Matrix.of fun i j => c (i,j)
  have f (s t) : P s t = (s+t) * ∑ i, ∑ j, A i j * s^i.val * t^j.val := by
    rw [fac,eq,Fintype.sum_prod_type];rfl
  exact ⟨A,rank T (W n) (genNodes_injective n _) (fun v => generic_velocity v) size P ne tests A f,f⟩
#print axioms quotient
end
end Harborth.SplitAll.RankOne
