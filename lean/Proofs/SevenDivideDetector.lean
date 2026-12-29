import EvenStageDivide
import SymmetricEvenDetector
import ParallelSmallOddSeries

/-! The local detector after the seven-row division, for any number of columns. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.SixColumn Finset
noncomputable section
variable {K : Type} [Field K] {n b : ℕ} {u : Fin n → K}
set_option maxHeartbeats 1400000

def entry (K : Type) [Field K] (T : Tournament (Fin n)) (i j : Fin n) :=
  tourEntry (K:=K) (T.adj i j)

lemma entry_tour [CharP K 2] (T : Tournament (Fin n)) : Tour (entry K T) := by
  constructor
  · intro i j
    unfold entry
    cases T.adj i j <;> simp [tourEntry]
  · intro i j ne
    exact tourEntry_add_complete T ne

lemma tri_box (hu : Function.Injective u) {Q : Tri K n} (s : Tri.Sym Q) (cap : Tri.Width b Q) :
    Box u (fun i j => Tri.value Q (u i) (u j)) b := by
  have h (i : Fin n) : SixColumn.Bound u (fun j => Tri.value Q (u i) (u j)) b := by
    intro k hk
    simp only [M,Tri.value,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun r _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    by_cases z : Q r t = 0
    · simp [z]
    have ht := (cap r t z).2
    trans (Q r t * u i ^ r.val) * ∑ j, SixColumn.wt u j * u j ^ (t.val + k)
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ => by rw [pow_add]; ring
    rw [wtMoment hu _ (by omega),if_neg (by omega),mul_zero]
  exact ⟨h,fun i => by simp_rw [Tri.swap s _ (u i)]; exact h i⟩

lemma tri_zero (hu : Function.Injective u) {Q : Tri K n}
    (z : ∀ i j, Tri.value Q (u i) (u j) = 0) : Q = 0 := by
  open Harborth.ParallelSmallOdd in
    have e (i j) : series (fun p => series (Q p) (u j)) (u i) = 0 := by
      rw [← z i j]
      simp only [series,Tri.value,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    funext p q
    exact series_inj hu le_rfl (c:=Q p)
      (fun j => series_inj hu le_rfl (c:=fun p => series (Q p) (u j)) (fun i => e i j) p) q

theorem quotient_zero [CharP K 2] (hu : Function.Injective u) (ind : Independent u)
    (T : Tournament (Fin n)) {Q : Tri K n} (s : Tri.Sym Q) (cap : Tri.Width b Q)
    (small : 2*b ≤ n) (z : ∀ p q, p < b → q < b →
      evenResponse u (entry K T) (fun i j => Tri.value Q (u i) (u j)) p q = 0) :
    Q = 0 := by
  have e := symmetric_square hu ind (entry_tour T) small (tri_box hu s cap)
    (fun i j => Tri.swap s (u i) (u j)) z
  exact tri_zero hu (fun i j => congrFun (congrFun e i) j)

#print axioms quotient_zero
end
end Harborth.BasePaper.Spoke.Seven
