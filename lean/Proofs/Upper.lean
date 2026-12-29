import HarborthUpperDrawings
import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
# Harborth's upper bound in a real straight-line drawing model

The archival calculation handles each block in canonical rational coordinates.
Here the six pair counts refer to one placement, and we minimize over actual
placements. We count crossings in pairs, also in the event of concurrence.
-/
namespace Harborth.Upper
open Harborth.MainConjecture
noncomputable section

abbrev Point := ℝ × ℝ
abbrev V (l m n : ℕ) := Fin l ⊕ Fin m ⊕ Fin n
abbrev Place (l m n : ℕ) := V l m n → Point

def det (p q r : Point) : ℝ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

def Cross (p q r s : Point) : Prop :=
  det r s p * det r s q < 0 ∧ det p q r * det p q s < 0

def bit (p q r s : Point) : ℕ := by
  classical
  exact if Cross p q r s then 1 else 0

variable {l m n : ℕ}

/-- Within a pair of parts there are two independent matchings per two
pairs of vertices. The strict ordering counts each choice once. -/
def block₂ (a : Fin l → Point) (b : Fin m → Point) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
    ∑ q ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 < q.2),
      (bit (a p.1) (b q.1) (a p.2) (b q.2) +
       bit (a p.1) (b q.2) (a p.2) (b q.1))

/-- With three parts the repeated part determines the block. -/
def block₃ (a : Fin l → Point) (b : Fin m → Point) (c : Fin n → Point) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
    ∑ q : Fin m × Fin n,
      (bit (a p.1) (b q.1) (a p.2) (c q.2) +
       bit (a p.2) (b q.1) (a p.1) (c q.2))

def count (f : Place l m n) : ℕ :=
  let a := fun i => f (.inl i)
  let b := fun j => f (.inr (.inl j))
  let c := fun k => f (.inr (.inr k))
  block₂ a b + block₂ b c + block₂ c a + block₃ a b c + block₃ b c a + block₃ c a b

def color : V l m n → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- All points distinct, and the supporting line of each edge contains
no other vertex. There is no restriction on triples in one part. -/
def Valid (f : Place l m n) : Prop :=
  Function.Injective f ∧ ∀ u v w, color u ≠ color v → w ≠ u → w ≠ v →
    det (f u) (f v) (f w) ≠ 0

def rect (l m n : ℕ) : ℕ := sInf {k | ∃ f : Place l m n, Valid f ∧ count f = k}

def pt (p : ℚ × ℚ) : Point := (p.1,p.2)
def place (l m n : ℕ) : Place l m n := pt ∘ threeLinePt l m n

lemma det_pt (p q r : ℚ × ℚ) : det (pt p) (pt q) (pt r) = ↑(cross2 p q r) := by
  simp [pt, det, cross2]

lemma bit_pt (p q r s : ℚ × ℚ) :
    bit (pt p) (pt q) (pt r) (pt s) = if segCross p q r s then 1 else 0 := by
  have h : Cross (pt p) (pt q) (pt r) (pt s) ↔ segCross p q r s := by
    unfold Cross segCross
    simp only [det_pt]
    norm_cast
  unfold bit
  split_ifs <;> simp_all

lemma bit_rot (p q r s : ℚ × ℚ) :
    bit (pt (rot3 p)) (pt (rot3 q)) (pt (rot3 r)) (pt (rot3 s)) =
    bit (pt p) (pt q) (pt r) (pt s) := by
  simp only [bit_pt, segCross_rot3]

def X (l : ℕ) (i : Fin l) : ℚ × ℚ := (axisCoord l i, 0)
def Y (l : ℕ) (i : Fin l) : ℚ × ℚ := (0, axisCoord l i)
def Zed (l : ℕ) (i : Fin l) : ℚ × ℚ := (-axisCoord l i, -axisCoord l i)

lemma rotX (l : ℕ) : rot3 ∘ X l = Y l := funext fun _ => rot3_axis0 _
lemma rotY (l : ℕ) : rot3 ∘ Y l = Zed l := funext fun _ => rot3_axis1 _
lemma rotZ (l : ℕ) : rot3 ∘ Zed l = X l := funext fun _ => rot3_axis2 _

lemma spin₂ (x : Fin l → ℚ × ℚ) (y : Fin m → ℚ × ℚ) :
    block₂ (pt ∘ (rot3 ∘ x)) (pt ∘ (rot3 ∘ y)) = block₂ (pt ∘ x) (pt ∘ y) := by
  simp only [block₂, Function.comp_apply, bit_rot]

lemma spin₃ (x : Fin l → ℚ × ℚ) (y : Fin m → ℚ × ℚ) (z : Fin n → ℚ × ℚ) :
    block₃ (pt ∘ (rot3 ∘ x)) (pt ∘ (rot3 ∘ y)) (pt ∘ (rot3 ∘ z)) =
    block₃ (pt ∘ x) (pt ∘ y) (pt ∘ z) := by
  simp only [block₃, Function.comp_apply, bit_rot]

lemma xy (l m : ℕ) : block₂ (pt ∘ X l) (pt ∘ Y m) = z l * z m := by
  rw [← crTwoColor_eq]
  simp only [block₂, Function.comp_apply, bit_pt, X, Y, crTwoColor]

lemma yz (l m : ℕ) : block₂ (pt ∘ Y l) (pt ∘ Zed m) = z l * z m := by
  simpa only [rotX, rotY, xy] using spin₂ (X l) (Y m)

lemma zx (l m : ℕ) : block₂ (pt ∘ Zed l) (pt ∘ X m) = z l * z m := by
  simpa only [rotY, rotZ, yz] using spin₂ (Y l) (Zed m)

lemma xyz (l m n : ℕ) :
    block₃ (pt ∘ X l) (pt ∘ Y m) (pt ∘ Zed n) = z l * (m*n/2) := by
  rw [← crThreeColor_eq]
  simp only [block₃, Function.comp_apply, bit_pt, X, Y, Zed, crThreeColor]

lemma yzx (l m n : ℕ) :
    block₃ (pt ∘ Y l) (pt ∘ Zed m) (pt ∘ X n) = z l * (m*n/2) := by
  simpa only [rotX, rotY, rotZ, xyz] using spin₃ (X l) (Y m) (Zed n)

lemma zxy (l m n : ℕ) :
    block₃ (pt ∘ Zed l) (pt ∘ X m) (pt ∘ Y n) = z l * (m*n/2) := by
  simpa only [rotX, rotY, rotZ, yzx] using spin₃ (Y l) (Zed m) (X n)

theorem count_place (l m n : ℕ) : count (place l m n) = H l m n := by
  let a := pt ∘ X l
  let b := pt ∘ Y m
  let c := pt ∘ Zed n
  change block₂ a b + block₂ b c + block₂ c a + block₃ a b c + block₃ b c a + block₃ c a b = _
  dsimp only [a,b,c]
  rw [xy,yz,zx,xyz,yzx,zxy, Nat.mul_comm n l]
  unfold H
  ring

lemma xy_x (i : Fin l) (j : Fin m) (k : Fin l) (h : k ≠ i) :
    cross2 (X l i) (Y m j) (X l k) ≠ 0 := by
  have ne : axisCoord l k ≠ axisCoord l i := (axisCoord_injective l).ne h
  simpa [cross2,X,Y] using neg_ne_zero.mpr (mul_ne_zero (axisCoord_ne_zero j) (sub_ne_zero.mpr ne))

lemma xy_y (i : Fin l) (j : Fin m) (k : Fin m) (h : k ≠ j) :
    cross2 (X l i) (Y m j) (Y m k) ≠ 0 := by
  have ne : axisCoord m k ≠ axisCoord m j := (axisCoord_injective m).ne h
  have eq : cross2 (X l i) (Y m j) (Y m k) = -axisCoord l i * (axisCoord m k - axisCoord m j) := by
    unfold cross2 X Y
    ring
  rw [eq]
  exact mul_ne_zero (neg_ne_zero.mpr (axisCoord_ne_zero i)) (sub_ne_zero.mpr ne)

lemma xy_z (i : Fin l) (j : Fin m) (k : Fin n) :
    cross2 (X l i) (Y m j) (Zed n k) ≠ 0 :=
  threeLine_cross_part_noncollinear i j k

lemma spin_det {p q r : ℚ × ℚ} (h : cross2 p q r ≠ 0) :
    cross2 (rot3 p) (rot3 q) (rot3 r) ≠ 0 := by rwa [cross2_rot3]

lemma flip_det {p q r : ℚ × ℚ} (h : cross2 p q r ≠ 0) : cross2 q p r ≠ 0 := by
  rw [show cross2 q p r = -cross2 p q r by unfold cross2; ring]
  exact neg_ne_zero.mpr h

lemma axis_spinX (i : Fin l) : rot3 (X l i) = Y l i := rot3_axis0 _
lemma axis_spinY (i : Fin l) : rot3 (Y l i) = Zed l i := rot3_axis1 _
lemma axis_spinZ (i : Fin l) : rot3 (Zed l i) = X l i := rot3_axis2 _

theorem valid_place (l m n : ℕ) : Valid (place l m n) := by
  constructor
  · have inj : Function.Injective pt := by
      rintro ⟨x,y⟩ ⟨a,b⟩ h
      simpa [pt] using h
    exact inj.comp (threeLinePt_injective l m n)
  intro u v w huv hu hv
  simp only [place,Function.comp_apply,det_pt,Ne, Rat.cast_eq_zero]
  rcases u with i | (i | i) <;> rcases v with j | (j | j) <;>
    try exact (huv rfl).elim
  all_goals rcases w with k | (k | k) <;> simp only [ne_eq,Sum.inl.injEq,Sum.inr.injEq] at hu hv
  · exact xy_x i j k hu
  · exact xy_y i j k hv
  · exact xy_z i j k
  · apply flip_det
    simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (spin_det (xy_y j i k hu))
  · apply flip_det
    simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (spin_det (xy_z j i k))
  · apply flip_det
    simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (spin_det (xy_x j i k hv))
  · exact flip_det (xy_x j i k hv)
  · exact flip_det (xy_y j i k hu)
  · exact flip_det (xy_z j i k)
  · simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (xy_z i j k)
  · simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (xy_x i j k hu)
  · simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (xy_y i j k hv)
  · simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (spin_det (xy_y i j k hv))
  · simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (spin_det (xy_z i j k))
  · simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (spin_det (xy_x i j k hu))
  · apply flip_det
    simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (xy_z j i k)
  · apply flip_det
    simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (xy_x j i k hv)
  · apply flip_det
    simpa only [axis_spinX,axis_spinY,axis_spinZ] using! spin_det (xy_y j i k hu)

theorem rect_le (l m n : ℕ) : rect l m n ≤ H l m n :=
  Nat.sInf_le (s := {k | ∃ f : Place l m n, Valid f ∧ count f = k})
    ⟨place l m n, valid_place l m n, count_place l m n⟩

#print axioms rect_le
end
end Harborth.Upper
