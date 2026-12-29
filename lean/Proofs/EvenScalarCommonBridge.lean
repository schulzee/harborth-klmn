import EvenScalarFactor
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ} {J : Coeff K}
variable {G : Grid K (2*a) (2*d)}

def comparison (T : Fin (2*a) → Tournament (Fin (2*d))) : Comparisons K a d :=
  fun r i j => tourEntry (K := K) ((T r).adj i j)

theorem RowAlt.common (t : G.RowAlt J) (s : StageCaps a d i J) (hd : 3 ≤ d)
    (T : Fin (2*a) → Tournament (Fin (2*d))) :
    G.Common (comparison T) J (G.rowMoments T J) (G.nextRows J) := by
  refine ⟨t.support s,t.factor s,?_⟩
  funext p q n
  simp only [rowMoments,EvenStage.Z,rowZ,lagWt_eq_lagrangeWeight]
  apply Finset.sum_congr rfl
  intro r _
  congr 2
  unfold EvenStage.response rowTest
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split
  next eq => subst k; simp
  rw [t.value s hd,lagWt_eq_lagrangeWeight,lagWt_eq_lagrangeWeight,CharTwo.sub_eq_add]
  unfold comparison rowK
  ring

theorem common_of_stage (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (s : StageCaps a d i J)
    (ex : Exchange J) {F : Coeff K} (st : StageA a d F (G.rowMoments T J)) :
    G.Common (comparison T) J (G.rowMoments T J) (G.nextRows J) :=
  (rowAlt ha hd ind T s ex st).common s hd T

#print axioms common_of_stage
end
end Harborth.EvenScalar.Grid
