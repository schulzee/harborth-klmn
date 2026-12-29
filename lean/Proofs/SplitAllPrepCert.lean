import SplitAllShiftTests
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll Polynomial Finset
open Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {m n A p b t α R : ℕ}
set_option maxHeartbeats 1600000

def CanShift (x : Fin n → K) (y : Fin m → K) :=
  ∃ φ : K →+* Fr K, (∀ i, φ (x i) = OrderOne.Shift.base (x i) + inc X) ∧
    ∀ i, φ (y i) = OrderOne.Shift.base (y i)

lemma row_shift (N M : ℕ) : CanShift (cols N M) (rows N M) := by
  obtain ⟨φ,h,k⟩ := OrderOne.field_shift N M true
  exact ⟨φ,fun i => by simp [k,OrderOne.Shift.base,inc],fun i => by simp [h,OrderOne.Shift.base,inc]⟩

lemma col_shift (N M : ℕ) : CanShift (rows N M) (cols N M) := by
  obtain ⟨φ,h,k⟩ := OrderOne.field_shift N M false
  exact ⟨φ,fun i => by simp [h,OrderOne.Shift.base,inc],fun i => by simp [k,OrderOne.Shift.base,inc]⟩

theorem prep_cert [Infinite K] [CharP K 2] {D : Data K m n} {r : Fin m}
    (ind : Independent D.u D.x) (sh : CanShift D.u D.x)
    (bound : p+2 ≤ m) {T : Fin m → Fin n → Fin n → K}
    (bit : ∀ z i j, T z i j = 0 ∨ T z i j = 1)
    (free : FreeEdits D r A p b α T)
    (cover : Wide.Cover D.u D.x T (A-t) p b R) :
    Prep D r A p b α R t := by
  intro m' n' J h eq top cap div cross tests
  obtain ⟨φ,hx,hy⟩ := sh
  obtain ⟨B,N,s,F,btop,bcap,hB,hF⟩ := shift_face top cap div φ
  apply face_ne btop
  apply Wide.injective D.u D.x T ((Wide.cover_iff ind D.hx bound bit).mp cover) bound bcap
  apply transfer_tests φ s N F hx hy bit hB hF
  intro k l u hk hl hu
  rw [← tests k l u hk hl hu]
  refine sum_congr rfl fun z _ => congrArg (lagrangeWeight D.x z * D.x z^u * ·) ?_
  unfold localTest
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : T z i j = D.matrix r i z j
  · rw [e]
  simp [EvenScalar.Grid.tested,free eq top cap cross z i j e]

#print axioms prep_cert
end
end Harborth.EvenStage.Cluster
