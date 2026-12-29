import BundleAllE2Box
import BundleAllTerminal

namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenScalar.Grid.Odd
open OrderOne.Shift BundleAll
noncomputable section
variable {a d m n L : ℕ}
set_option maxHeartbeats 1500000

theorem e2_piece (D : Harborth.PoleCoefficients.Odd a d)
    (r : Fin (2*a+1)) (t : Fin (2*d)) (A : Array4 (Joint (2*a+1) (2*d)) m n)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (_la : L < a) (_ld : L < d) (_pos : 2 ≤ L)
    (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (cond : Conditions D r t L (value A)) (cap : SumCaps a d L (switch A))
    (low : ∀ i j k l, A i j k l ≠ 0 → k.val ≤ a+1 ∧ (d+2 ≤ i.val → k.val+i.val+1 ≤ a+d))
    (f g l : ℕ) (hf : f+4 ≤ d) (hg : g ≤ d+1) (hl : l ≤ a+2) :
    piece D.transpose (diff D.transpose t r) A f g (a-2) l = 0 := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  by_cases nz : A = 0
  · simp [nz,piece,momentStrip,OrderOne.Shift.val,Harborth.EvenScalar.Grid.localTest,
      Harborth.EvenScalar.Grid.tested]
  obtain ⟨i,pi⟩ := peak nz
  obtain ⟨j,k,w,z⟩ := pi.nz
  have e := cap k w i j z
  unfold caps at e
  let c := d-1-f
  have eq : f+c+1=d := by unfold c; omega
  have hc : 3 ≤ c := by omega
  by_cases high : L < c
  · exact piece_zero _ _ pi _ _ _ _ (by omega)
  obtain ⟨u,pu⟩ := peak (switch_ne nz)
  obtain ⟨v,p,q,y⟩ := pu.nz
  have le := (low p q u v y).1
  let G : Harborth.EvenScalar.Grid (Joint (2*a+1) (2*d)) (2*a+1) (2*d) :=
    ⟨D.x,D.u,D.hx,D.hu,by omega,by omega⟩
  have ind : Independent G := by
    intro b w
    obtain ⟨δ,h⟩ := generic_velocity (n:=2*a+1+2*d) (Fin.addCases b w)
    refine ⟨δ,fun s => ?_,fun s => ?_⟩
    · simp [G,hx,EvenStage.rows,h]
    · simp [G,hu,EvenStage.cols,h]
  have bin : Binary (fun p q j => diff D.transpose t r j p q) := by
    intro b w x
    simp only [diff,CharTwo.sub_eq_add,CharTwo.add_sq,Data.matrix]
    split_ifs <;> simp
  rw [piece_eq D A G rfl rfl]
  apply Harborth.EvenScalar.Grid.Odd.extend G _ ind bin (by omega)
    (e2_box D A cap low f c eq hc) _ (by omega) (by omega) (by omega)
  intro x y z hx hy hz
  rw [← piece_eq D A G rfl rfl (diff D.transpose t r)]
  have h := key_zero cond c x z f y (by omega) (by omega) hy hx hz
  rw [pieces,piece_zero _ _ pu _ _ _ _ (by omega),zero_add] at h
  exact h

#print axioms e2_piece
end
end Harborth.EvenStage.Cluster
