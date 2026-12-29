import PoleCoefficientsTransfer

/-! Theorem 6 of nodes_v2: injectivity on every admissible odd pole
space over the joint rational function field. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
open Harborth.EvenScalar.Grid.Odd
noncomputable section
variable {a d L : ℕ} (D : Odd a d)
    {P : Pairing (FieldOf (2*a+1) (2*d)) (2*a+1) (2*d)}

lemma limit_zero (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ha : 2 ≤ a) (hd : 2 ≤ d) (hL : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (r : Fin (2*a+1)) (t : Fin (2*d))
    (b : Shape a d L → FieldOf (2*a+1) (2*d))
    (h : Check (D.along (root r t)) L (RingHom.id _) (family 0 b)) : b = 0 := by
  let _ := charP_genField_zmod2 (2*a+1+2*d)
  let K := FieldOf (2*a+1) (2*d)
  let G := D.along (root r t)
  let H : Harborth.EvenScalar.Grid K (2*a+1) (2*d) :=
    ⟨D.x,D.u,D.hx,D.hu,by omega,by omega⟩
  let R := fun p q j => D.matrix p t q j - D.matrix r t q j
  let C := fun i q j => D.matrix r i q j
  have sep (p i q j) : G.lift p i q j = R p q j + C i q j :=
    lift_root D.matrix r t p i q j
  have bin : Binary R := by
    intro p q j
    simp only [R,Data.matrix,CharTwo.sub_eq_add,CharTwo.add_sq]
    split_ifs <;> simp
  have ind : Independent H := by
    intro v w
    obtain ⟨δ,e⟩ := generic_velocity (n:=2*a+1+2*d) (Fin.addCases v w)
    refine ⟨δ,fun j => ?_,fun j => ?_⟩
    · simp [H,hx,rows,e]
    · simp [H,hu,cols,e]
  obtain ⟨cross,keys⟩ := (check_iff G _).mp h
  obtain ⟨U,dec⟩ := split_family hd b
  have tests : Tests G (family 0 b) a :=
    all_orders H G R C rfl rfl (path_root r t) (B:=D.matrix) rfl sep ind bin dec hd hL
      keys (fun _ => family 0 b) (j:=0) rfl (by intros; omega) (by intros; omega)
  obtain ⟨φ,e⟩ := rows_map (2*a+1) (2*d)
  have gx : G.x = rows _ _ := hx
  have z := translated_zero G (columnTour G adj) (by omega) (by omega) φ (gx.trans e.symm)
    (axes_of_generic G hx hu) (gx.symm ▸ rows_independent (2*a+1) (2*d))
    (order_column G adj) ho adj (path_root r t) rfl (D.root_binary r t)
    (family_alt b) cross keys tests
  funext w
  rw [← family_get w b D,z,map_zero]; rfl

theorem low_is_zero (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ha : 2 ≤ a) (hd : 2 ≤ d) (hL : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    (J : Coeff (FieldOf (2*a+1) (2*d)) a d L)
    (hJ : J ∈ (D.along P).space a d L 1) (low : Low J) : J = 0 := by
  let _ := charP_genField_zmod2 (2*a+1+2*d)
  let r : Fin (2*a+1) := ⟨0,by omega⟩
  let t : Fin (2*d) := ⟨0,by omega⟩
  have hh : J ∈ (D.along (root r t)).space a d L 1 := by
    change J ∈ (D.replaceLift (lift D.matrix (root r t))).space a d L 1
    rw [D.space_path 1 ho (path_root r t) hp]
    exact hJ
  by_contra ne
  obtain ⟨b,nb,z⟩ := transfer (D.along (root r t)) hx hu (D.root_binary r t) J ne hh low
  exact nb (limit_zero D hx hu ha hd hL ho adj r t b z)

theorem all_orders_coefficients (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ha : 2 ≤ a) (hd : 2 ≤ d) (hL : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P) :
    ∀ J ∈ (D.along P).space a d L 1, ∀ I ∈ (D.along P).space a d L 1,
      (∀ k, 1 ≤ k → k ≤ min (L-1) (d-3) → project J k = project I k) → J = I :=
  (determines_iff _).mpr (low_is_zero D hx hu ha hd hL ho adj hp)

theorem pole_one (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ha : 2 ≤ a) (hd : 2 ≤ d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P) :
    (D.along P).space a d 1 1 = ⊥ :=
  empty_window _ (low_is_zero D hx hu ha hd (by omega) ho adj hp) (Or.inl le_rfl)

#print axioms all_orders_coefficients
#print axioms pole_one
end
end Harborth.PoleCoefficients
