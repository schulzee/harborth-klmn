import PoleCoefficientsInjective
import EvenStageBridge

/-! The order-two coefficient theorem, six_openai §2, over the
joint rational function field. Paths are arbitrary. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {a d L : ℕ}

abbrev FieldOf (m n : ℕ) := GenField (m+n) (ZMod 2)
abbrev Odd (a d : ℕ) := Data (FieldOf (2*a+1) (2*d)) (2*a+1) (2*d)
lemma rows_map (m n : ℕ) :
    ∃ φ : GenField m (ZMod 2) →+* FieldOf m n, φ ∘ genNodes m (ZMod 2) = rows m n := by
  let A := MvPolynomial (Fin m) (ZMod 2)
  let B := MvPolynomial (Fin (m+n)) (ZMod 2)
  let g : A →+* FieldOf m n := (algebraMap B (FieldOf m n)).comp
    (MvPolynomial.rename (Fin.castAdd n)).toRingHom
  have inj : Function.Injective g :=
    (IsFractionRing.injective B (FieldOf m n)).comp
      (MvPolynomial.rename_injective _ (Fin.castAdd_injective _ _))
  refine ⟨IsFractionRing.lift inj,?_⟩
  funext i
  rw [Function.comp_apply,genNodes,IsFractionRing.lift_algebraMap]
  simp [g,rows,genNodes,A,B,MvPolynomial.rename_X]

lemma rows_independent (m n : ℕ) : Tri.Independent (rows m n) := by
  intro i
  let v : Fin m → FieldOf m n := fun j => if i=j then 1 else 0
  obtain ⟨D,h⟩ := generic_velocity (n:=m+n) (Fin.addCases v (fun _ => 0))
  exact ⟨D,fun j => by simp [rows,h,v]⟩

variable (D : Odd a d)

lemma axes_of_generic (hx : D.x = rows _ _) (hu : D.u = cols _ _) : Axes D := by
  intro p q k l
  rw [hx,hu]
  exact ⟨(genericAxes (2*a+1) (2*d) k l p q).swap⟩

theorem low_zero (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ha : 1 ≤ a) (hd : 3 ≤ d) (hL : L ≤ 2)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing (FieldOf (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P)
    (J : Coeff (FieldOf (2*a+1) (2*d)) a d L)
    (hJ : J ∈ (D.along P).space a d L 1) (h : Low J) : J = 0 := by
  let _ := charP_genField_zmod2 (2*a+1+2*d)
  let r : Fin (2*a+1) := ⟨0,by omega⟩
  let t : Fin (2*d) := ⟨0,by omega⟩
  let G := D.along (root r t)
  have hh : J ∈ G.space a d L 1 := by
    change J ∈ (D.replaceLift (lift D.matrix (root r t))).space a d L 1
    rw [D.space_path 1 ho (path_root r t) hp]
    exact hJ
  obtain ⟨φ,e⟩ := rows_map (2*a+1) (2*d)
  have gx : G.x = rows _ _ := hx
  apply zero_of_eval D
  exact translated_zero G (columnTour G adj) ha (by omega) φ (gx.trans e.symm)
    (axes_of_generic G hx hu) (gx.symm ▸ rows_independent (2*a+1) (2*d))
    (order_column G adj) ho adj (path_root r t) rfl (D.root_binary r t)
    (low_alt h) hh.1 (tiers_eval G hh.2) (initial G (path_root r t) rfl hd hL h hh.2)

theorem top_coefficient (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ha : 1 ≤ a) (hd : 3 ≤ d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing (FieldOf (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P) :
    ∀ J ∈ (D.along P).space a d 2 1, ∀ I ∈ (D.along P).space a d 2 1,
      project J 1 = project I 1 → J = I :=
  determines_two _ (low_zero D hx hu ha hd le_rfl ho adj hp)

#print axioms top_coefficient
end
end Harborth.PoleCoefficients
