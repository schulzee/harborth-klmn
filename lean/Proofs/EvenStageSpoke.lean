import EvenStageMain
import SpokeNoPole
import SixColumn

/-! Transport order-one and six-column order-two vanishing to the
projective grid. Rename the generators to the surviving row and
column labels, avoiding the centres. -/
namespace Harborth.BasePaper.Spoke
open Harborth.Paper1 Harborth.Paper2 Harborth.Upper Harborth.EvenStage Pencil
noncomputable section
variable {a d h m : ℕ}

def survivor (r : Fin m → Fin (2*a+1)) :
    Fin (m+2*d) → V (2*a+1) (2*d) (2*h+1) :=
  Fin.addCases (fun i => .inl (r i)) (fun j => .inr (.inl j))

lemma survivor_inj (r : Fin m → Fin (2*a+1)) (hr : Function.Injective r) :
    Function.Injective (survivor (d:=d) (h:=h) r) := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [survivor,hr.eq_iff]

theorem survivor_field (r : Fin m → Fin (2*a+1)) (hr : Function.Injective r) :
    ∃ φ : EvenStage.Joint m (2*d) →+* Base a d h,
      (∀ i, φ (rows m (2*d) i) = (grid a d h).s (r i)) ∧
      (∀ j, φ (cols m (2*d) j) = (grid a d h).t j) := by
  let A := MvPolynomial (Fin (m+2*d)) (ZMod 2)
  let B := Ring3 (2*a+1) (2*d) (2*h+1)
  let g : A →+* Base a d h := (algebraMap B (Base a d h)).comp
    (MvPolynomial.rename (survivor (d:=d) (h:=h) r)).toRingHom
  have inj : Function.Injective g := (IsFractionRing.injective B (Base a d h)).comp
    (MvPolynomial.rename_injective _ (survivor_inj r hr))
  refine ⟨IsFractionRing.lift inj,?_,?_⟩
  · intro i
    rw [rows,genNodes,IsFractionRing.lift_algebraMap]
    simp [g,A,B,Ring3,MvPolynomial.rename_X,survivor,grid,termGrid,Pencil.generic,gen]
  · intro j
    rw [cols,genNodes,IsFractionRing.lift_algebraMap]
    simp [g,A,B,Ring3,MvPolynomial.rename_X,survivor,grid,termGrid,Pencil.generic,gen]


theorem odd_order_one_grid (ha : 2 ≤ a) (hd : 2 ≤ d)
    (D : EvenStage.Data (Base a d h) (2*a+1) (2*d))
    (hx : D.x = (grid a d h).s) (hu : D.u = (grid a d h).t)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Base a d h) (2*a+1) (2*d)} (hp : Path P) :
    (D.along P).space a d 1 1 = ⊥ := by
  let _ := Pencil.charTwo (2*a+1) (2*d) (2*h+1)
  let p : Fin (2*a+1) := ⟨0,by omega⟩
  obtain ⟨φ,hr,hc⟩ := survivor_field (d:=d) (h:=h) p.succAbove Fin.succAbove_right_injective
  let _ := φ.toAlgebra
  let S : EvenStage.Data.Original a d := {
    x := rows _ _
    u := cols _ _
    hx := (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
    hu := (genNodes_injective _ (ZMod 2)).comp (Fin.natAdd_injective _ _)
    bit := (D.remove p).bit
    lift := 0 }
  have em : EvenStage.Data.Embedded (D.remove p) S := by
    refine ⟨?_,?_,rfl⟩
    · funext i
      change D.x (p.succAbove i) = φ (rows _ _ i)
      rw [hx,hr]
    · funext j
      change D.u j = φ (cols _ _ j)
      rw [hu,hc]
  exact odd_order_one ha hd D p S rfl rfl em ho adj hp

theorem odd_order_two_six_grid (ha : 4 ≤ a)
    (D : EvenStage.Data (Base a 3 h) (2*a+1) 6)
    (hx : D.x = (grid a 3 h).s) (hu : D.u = (grid a 3 h).t)
    (ho : orthogonal (binary D.bit)) (adj : Adjacency (binary D.bit))
    {P : Pairing (Base a 3 h) (2*a+1) 6} (hp : Path P) :
    (D.along P).space a 3 2 1 = ⊥ := by
  obtain ⟨φ,hr,hc⟩ := survivor_field (a:=a) (d:=3) (h:=h) id Function.injective_id
  let _ := φ.toAlgebra
  let S := (SixColumn.source D.bit).extend (Base a 3 h)
  have eq : D.along P = S.along P := by
    refine EvenStage.Data.along_eq (D:=D) (T:=S) ?_ ?_ rfl P
    · funext i
      change D.x i = φ (rows _ _ i)
      rw [hx,hr]; rfl
    · funext j
      change D.u j = φ (cols _ _ j)
      rw [hu,hc]
  rw [eq]
  exact SixColumn.six_column_base ha D.bit adj ho (Base a 3 h) P hp

#print axioms odd_order_one_grid
#print axioms odd_order_two_six_grid
end
end Harborth.BasePaper.Spoke

