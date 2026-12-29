import EightTranslation
import EightSquare
import EightSwitch
import EvenStageGridField
import SevenTraceGeneric
import EvenStageSpoke
/-! All eight-column pole equations reduce to the agreement theorem.
No geometric realization of the binary matrix is needed. -/
namespace Harborth.EvenStage.Eight
open Harborth.BasePaper Harborth.BasePaper.Spoke Harborth.Paper2
noncomputable section
variable {m h : ℕ}

theorem grid_ind (D : EvenStage.Data (Base m 4 h) (2*m+1) 8)
    (hx : D.x = (grid m 4 h).s) (hu : D.u = (grid m 4 h).t) : D.JointIndependent := by
  intro v w
  obtain ⟨δ,e⟩ := label_velocity (l:=2*m+1) (m:=8) (n:=2*h+1) (Sum.elim v (Sum.elim w 0))
  rw [hx,hu]
  exact ⟨δ,fun i => e (.inl i),fun j => e (.inr (.inl j))⟩

theorem via_agreement (hm : 4 ≤ m)
    (D : EvenStage.Data (Base m 4 h) (2*m+1) 8)
    (hx : D.x = (grid m 4 h).s) (hu : D.u = (grid m 4 h).t)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Base m 4 h) (2*m+1) 8} (hp : Path P)
    (agree : ∀ M A, A ≠ 0 → emom D M A → Agreement D M A) :
    (D.along P).space m 4 2 1 = ⊥ := by
  let := Pencil.charTwo (2*m+1) 8 (2*h+1)
  let := Pencil.infinite (l:=2*m+1) (m:=8) (n:=2*h+1) (by omega)
  let r : Fin (2*m+1) := ⟨0,by omega⟩
  let t : Fin 8 := 0
  have wo := weighted D ho r t
  have wa := weighted_adj D adj
  have ind := grid_ind D hx hu
  have eq : (D.along P).space m 4 2 1 = (D.along (root r t)).space m 4 2 1 :=
    Data.space_path (d:=4) 1 D wo hp (path_root r t)
  rw [eq]
  apply eq_bot_iff.mpr
  intro J mem
  change J = 0
  by_contra ne
  obtain ⟨φ,fs,ft⟩ := row_translation_map m 4 h
  obtain ⟨A,nz,f⟩ := translation D r t φ (by rw [hx];exact fs) (by rw [hu];exact ft) J mem ne
  obtain ⟨ψ,hψ⟩ := grid_rows_map m 4 h
  have nh : primary A ≠ 0 := fun z =>
    nz (Fits.low_zero D r t (by omega) ψ (hx.trans hψ) ind wo wa f (f.low z))
  have agr := agree _ _ nh (Fits.emom D A hm r t f)
  obtain ⟨η,corr⟩ := switch_agreement D r _ agr
  exact nh (final_square (switch D η) A hm r t ind (switch_orth D η wo) (switch_adj D η wa)
    (switch_fits D η r t f) corr)

#print axioms via_agreement
end
end Harborth.EvenStage.Eight
