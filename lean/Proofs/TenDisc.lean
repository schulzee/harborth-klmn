import TenDiscSymmetry

/-! Ten columns, §11 Case I. The discrepancy equations from an affine
gauge, for both leading strips. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.EvenScalar Finset Discrepancy
noncomputable section
variable {K : Type} [Field K] [CharP K 2] (D : Data K 9 10) (r : Row) (t : Col)
    (P : Slice K)

theorem disc [Infinite K] (hp : P ≠ 0) (g : AffineGauge D r t P)
    (F : Subfield K) (xf : ∀ p, D.x p ∈ F) (hu : AlgebraicIndependent F D.u)
    (U : K → K → K → K) (box : Box 3 3 1 U)
    (mom : ∀ i b : ℕ, i ≤ 5 → b ≤ 5 → HH D r t (fun s v y => (s+y)*U s v y*v^i*y^b) = 0) :
    ∀ g k l : ℕ, g ≤ 2 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => (weightPoly D.u (exceptional D P)).eval v *
        U s v y * v^g * (s^k*y^l+s^l*y^k)) = 0 := by
  obtain ⟨M,supp,e⟩ := Discrepancy.replace D r t g
  intro i k l hi hk hl
  let A := weightPoly D.u (exceptional D P)
  have ha : A.natDegree ≤ 2 := weightPoly_degree D.u _ (exceptional_card D P hp)
  have ba : Box 0 2 0 (fun _ v _ => A.eval v) :=
    ⟨fun _ _ => Deg.konst _,fun _ _ => ⟨A,ha,fun _ => rfl⟩,fun _ _ => Deg.konst _⟩
  have bi : Box 0 i 0 (fun _ v _ : K => v^i) :=
    ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.power _,fun _ _ => Deg.konst _⟩
  have b := (ba.mul box (g:=3) (h:=5) (i:=1) le_rfl le_rfl le_rfl).mul bi
    (g:=3) (h:=7) (i:=1) le_rfl (by omega) le_rfl
  rw [e _ (b.mul (pair_box k l hk (by omega)) (by decide) (by decide) (by decide))]
  apply difference (V:=fun s v y => A.eval v * U s v y * v^i) _ k l hk (by omega)
  intro a b hb
  exact all_scaled F xf hu hp supp A ha (weightPoly_zero D.u _) i a b hi
    (moments D M U e box mom (by omega))

theorem discG (g : AffineGauge D r t P) (G : K → K → K → K) (box : Box 1 2 0 G)
    (van : ∀ s v y, Discrepancy.root s (atCol P v) = 0 → G s v y = 0) :
    ∀ g k l : ℕ, g ≤ 4 → k ≤ 4 → l ≤ 2 →
      HH D r t (fun s v y => G s v y * v^g * (s^k*y^l+s^l*y^k)) = 0 := by
  obtain ⟨M,supp,e⟩ := Discrepancy.replace D r t g
  intro i k l hi hk hl
  have bi : Box 0 i 0 (fun _ v _ : K => v^i) :=
    ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.power _,fun _ _ => Deg.konst _⟩
  have b := box.mul bi (g:=1) (h:=6) (i:=0) le_rfl (by omega) le_rfl
  rw [e _ (b.mul (pair_box k l hk (by omega)) (by decide) (by decide) (by decide))]
  unfold total block
  refine sum_eq_zero fun j _ => sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases pq : p = q
  · subst q; simp [mul_comm (D.x p ^ l) (D.x p ^ k),CharTwo.add_self_eq_zero]
  by_cases nz : M p j q = 0
  · simp [nz]
  simp [van _ _ (D.x q) (supp p j q pq nz)]

#print axioms disc
#print axioms discG
end
end Harborth.EvenStage.Ten
