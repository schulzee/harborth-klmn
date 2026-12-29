import SplitAllOrthogonal
/-! Card 142, Lemma 2a. No nonzero rank-one quotient. -/
namespace Harborth.SplitAll.RankOne
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.EvenScalar
open Harborth.EvenStage.BundleAll Finset Matrix Polynomial
noncomputable section
variable {K : Type} [Field K] {n m k : ℕ}
set_option maxHeartbeats 2000000

def vectors (m : ℕ) (x : Fin n → K) (f : K[X]) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i j => lagrangeWeight x i * f.eval (x i) * x i ^ j.val

theorem independent (x : Fin n → K) (hx : Function.Injective x) (f : K[X])
    (nf : f ≠ 0) (cap : f.natDegree+m+3 ≤ n) :
    Function.Injective (vectors m x f).mulVec := by
  classical
  apply (injective_iff_map_eq_zero (vectors m x f).mulVecLin).mpr
  intro v h
  let S := univ.filter fun i => f.eval (x i) ≠ 0
  have small : Sᶜ.card ≤ f.natDegree := by
    by_contra! bad
    apply nf
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
      (hx.comp (Subtype.val_injective (p:=fun i => i ∈ Sᶜ)))
    · intro i
      have e := i.property
      simpa [S] using e
    simpa only [Fintype.card_coe] using bad
  rw [card_compl,Fintype.card_fin] at small
  funext r
  refine interpolate hx v (A:=m) (by intros;omega) S (by omega) ?_ r
  intro i hi
  have off : f.eval (x i) ≠ 0 := (mem_filter.mp hi).2
  apply (mul_eq_zero.mp (show lagrangeWeight x i * f.eval (x i) * series v (x i) = 0 from ?_)).resolve_left
    (mul_ne_zero (lagrangeWeight_ne_zero hx i) off)
  change _ = (0 : Fin n → K) i
  rw [← h]
  simp only [series,mul_sum,mulVecLin_apply,mulVec,dotProduct,vectors,Matrix.of_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma moments (x : Fin n → K) (hx : Function.Injective x) (f : K[X])
    (cap : f.natDegree+m+3 ≤ n) : H x (vectors m x f) := by
  intro j
  have deg : Deg f.natDegree (fun t => f.eval t) := ⟨f,le_rfl,by simp⟩
  have base := deg.mul (Deg.power j.val) (le_refl _)
  constructor
  · simpa only [vectors,Matrix.of_apply,mul_assoc] using
      (base.mono (by omega : f.natDegree+j.val ≤ n-2)).sum hx (by omega)
  rw [← ((Deg.power 2).mul base (by omega : 2+(f.natDegree+j.val) ≤ n-2)).sum hx (by omega)]
  exact sum_congr rfl fun _ _ => by simp only [vectors,Matrix.of_apply];ring

variable [CharP K 2]

theorem no_rank_one (T : Tournament (Fin n)) (x : Fin n → K) (hx : Function.Injective x)
    (ind : SixColumn.Independent x) (size : m+k+1=n)
    (f g : K[X]) (hf : f.natDegree+2 ≤ k) (hg : g.natDegree+2 ≤ m)
    (tests : ∀ r < m, ∀ l < k,
      response T x (fun s t => (s+t)*f.eval s*g.eval t) r l = 0) :
    f = 0 ∨ g = 0 := by
  by_contra! bad
  have le : m+k+2 ≤ n := by
    apply bound T x hx (by omega) ind (vectors m x f) (vectors k x g)
      (independent x hx f bad.1 (by omega)) (independent x hx g bad.2 (by omega))
      (moments x hx f (by omega)) (moments x hx g (by omega))
    intro p q
    rw [← tests p.val p.isLt q.val q.isLt]
    simp only [row,vectors,Matrix.of_apply,mul_sum,response,lagWt_eq_lagrangeWeight,
      CharTwo.sub_eq_add,mask]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  omega
#print axioms no_rank_one
end
end Harborth.SplitAll.RankOne
