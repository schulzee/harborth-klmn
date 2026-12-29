import TenTranslation
import EvenStageSpoke
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]
open Polynomial
set_option maxHeartbeats 1600000

open Harborth.Paper2 Harborth.BasePaper.Spoke
abbrev K₀ := Joint 9 10
def Closes (C : Data K₀ 9 10 → Row → Col → Arr K₀ → Prop) :=
  ∀ (D : Data K₀ 9 10) (r : Row) (t : Col), D.x = rows _ _ → D.u = cols _ _ →
    orthogonal D.matrix → Adjacency D.matrix → ∀ J : Arr K₀,
    Fits (D.along (root r t)) J → Final J → C D r t J → J = 0

theorem via_cases (one : Closes CaseI) (two : Closes CaseII)
    (D : Data K₀ 9 10) (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing K₀ 9 10} (hp : Path P) : (D.along P).space 4 5 2 1 = ⊥ := by
  let := charP_genField_zmod2 (9+10)
  have wo := weighted D ho 0 0
  have wa := weighted_adj D adj
  have eq : (D.along P).space 4 5 2 1 = (D.along (root 0 0)).space 4 5 2 1 :=
    Data.space_path (a:=4) (d:=5) 1 D wo hp (path_root 0 0)
  rw [eq]
  apply eq_bot_iff.mpr
  intro J mem
  change J = 0
  by_contra ne
  obtain ⟨A,nz,fit,fin,alt⟩ := translation D hx hu 0 0 mem ne
  exact nz (alt.elim (one D 0 0 hx hu wo wa A fit fin) (two D 0 0 hx hu wo wa A fit fin))

def source (R : Row → Col → Row → Col → Bool) : Data K₀ 9 10 where
  x := rows _ _
  u := cols _ _
  hx := (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
  hu := (genNodes_injective _ (ZMod 2)).comp (Fin.natAdd_injective _ _)
  bit := R
  lift := 0

theorem grid_via_cases (one : Closes CaseI) (two : Closes CaseII) {h : ℕ}
    (D : Data (Base 4 5 h) 9 10)
    (hx : D.x = (grid 4 5 h).s) (hu : D.u = (grid 4 5 h).t)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Base 4 5 h) 9 10} (hp : Path P) :
    (D.along P).space 4 5 2 1 = ⊥ := by
  let := charP_genField_zmod2 (9+10)
  let := Harborth.BasePaper.Pencil.charTwo 9 10 (2*h+1)
  obtain ⟨φ,hr,hc⟩ := survivor_field (a:=4) (d:=5) (h:=h) id Function.injective_id
  let _ := φ.toAlgebra
  let S := source D.bit
  have eq : D.along (root 0 0) = (S.extend (Base 4 5 h)).along (root 0 0) := by
    refine Data.along_eq (D:=D) (T:=S.extend (Base 4 5 h)) ?_ ?_ rfl (root 0 0)
    · funext i
      change D.x i = φ (rows _ _ i)
      rw [hx,hr]; rfl
    · funext j
      change D.u j = φ (cols _ _ j)
      rw [hu,hc]
  have path : (D.along P).space 4 5 2 1 = (D.along (root 0 0)).space 4 5 2 1 :=
    Data.space_path (a:=4) (d:=5) 1 D (weighted D ho 0 0) hp (path_root 0 0)
  rw [path,eq,Data.extend_root]
  have le := Data.extend_dim (S.along (root 0 0)) (Base 4 5 h) 4 5 2 1
  rw [via_cases one two S rfl rfl ho adj (path_root 0 0)] at le
  apply Submodule.finrank_eq_zero.mp
  apply Nat.eq_zero_of_le_zero
  simpa using le
#print axioms via_cases
#print axioms grid_via_cases

end
end Harborth.EvenStage.Ten

