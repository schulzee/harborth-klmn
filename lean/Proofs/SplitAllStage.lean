import SplitAllOrders
/-! Stage-local edits. Each test may use the alternating, support and
moment conditions of its current member and the full history of its shifts. -/
namespace Harborth.EvenStage.Cluster.Stage
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll
open Harborth.PoleCoefficients (Odd)
open Harborth.EvenScalar.Grid Finset
noncomputable section
variable {K : Type} [Field K] {a d L C T m n A u N M R p b α : ℕ}
set_option maxHeartbeats 1800000

def Pass (J : Array4 K m n) (D : Data K N M) (r : Fin N) (A p b α R u : ℕ) :=
  ∀ {h : I m}, h.val = α → Peak J h →
    FaceCap J h A p b → (∀ y x v, J h y x v ≠ 0 → u ≤ x.val) → Crossing D J →
    Tests D.u D.x R b p (fun z i j => D.matrix r i z j) (face J h) → False

def Test (W : ∀ {m n}, Array4 K m n → Prop) (D : Data K N M) (r : Fin N)
    (A p b α R u : ℕ) :=
  ∃ T : Fin N → Fin M → Fin M → K, (∀ z i j, T z i j = 0 ∨ T z i j = 1) ∧
    Wide.Cover D.u D.x T (A-u) p b R ∧
    ∀ {m n} {J : Array4 K m n} {h : I m}, W J → h.val = α → Peak J h →
      FaceCap J h A p b → (∀ y x v, J h y x v ≠ 0 → u ≤ x.val) → Crossing D J →
      ∀ z i j, T z i j ≠ D.matrix r i z j → face J h (D.u i) (D.x z) (D.u j) = 0

lemma Test.pass [Infinite K] [CharP K 2] {D : Data K N M} {r : Fin N}
    {W : ∀ {m n}, Array4 K m n → Prop} {J : Array4 K m n}
    (test : Test W D r A p b α R u) (ind : Cluster.Independent D.u D.x) (sh : CanShift D.u D.x)
    (bound : p+2 ≤ N) (mem : W J) : Pass J D r A p b α R u := by
  obtain ⟨T,bit,cover,free⟩ := test
  intro h eq top cap div cross tests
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
  simp [EvenScalar.Grid.tested,free mem eq top cap div cross z i j e]

variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))

def Initial (L C T : ℕ) (J : Array4 K m n) :=
  Alt4 J ∧ Conditions D r t L (value J) ∧ Start a d L J ∧ Limits a d C T J

def Shifted (rows : Bool) (L : ℕ) (W : ∀ {m n}, Array4 K m n → Prop) (J : Array4 K m n) :=
  Alt4 J ∧ Conditions D r t L (value J) ∧ ∃ B, W (m:=m) (n:=n) B ∧
    ∀ i j k l, J i j k l ≠ 0 → if rows then Source (switch B) k l i j else Source B i j k l

def AtRow (L C T u : ℕ) (J : Array4 K m n) :=
  let first := fun {m n} (B : Array4 K m n) => Shifted D r t false L (Initial D r t L C T) B
  if u = 2 then Shifted D r t true L (fun B => first B ∧ Limits a d C 2 B) (switch J)
  else first (switch J)

def AtCol (L C T u : ℕ) (J : Array4 K m n) :=
  let first := fun {m n} (B : Array4 K m n) => Shifted D r t true L (Initial D r t L C T) B
  if u = 1 then Shifted D r t false L (fun B => first B ∧ Limits a d 1 T B) J
  else first J

#print axioms Test.pass
end
end Harborth.EvenStage.Cluster.Stage
