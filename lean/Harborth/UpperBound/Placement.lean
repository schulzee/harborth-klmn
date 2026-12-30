import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Harborth.Statement
import Harborth.UpperBound.Construction

/-!
# The count of a placement of the vertices
The number of crossing pairs of segments by signs of determinants (`count`), the placement on three
lines with count `H l m n` (`count_place`), and the proof that the block formula counts each pair
of edges once (`ordered_count`). Paper: Proposition `prop:upper`.
-/

/-! ### Count -/
section
namespace Harborth.Upper
open Harborth.Formula
noncomputable section

abbrev Place (l m n : ℕ) := Vertex l m n → Point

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

def color : Vertex l m n → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- All points distinct, and the supporting line of each edge contains
no other vertex. There is no restriction on triples in one part. -/
def Valid (f : Place l m n) : Prop :=
  Function.Injective f ∧ ∀ u v w, color u ≠ color v → w ≠ u → w ≠ v →
    det (f u) (f v) (f w) ≠ 0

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

end
end Harborth.Upper
end

/-! ### Edges -/
section
namespace Harborth.Upper
noncomputable section
open Harborth.Formula

variable {l m n : ℕ}

lemma bit_swap (p q r s : Point) : bit p q r s = bit r s p q := by
  by_cases h : Cross p q r s
  · have h' : Cross r s p q := And.symm h
    simp [bit,h,h']
  · have h' : ¬ Cross r s p q := fun e => h (And.symm e)
    simp [bit,h,h']

lemma bit_rev (p q r s : Point) : bit p q r s = bit p q s r := by
  have same : Cross p q r s ↔ Cross p q s r := by
    have e (x) : det s r x = -det r s x := by unfold det; ring
    unfold Cross
    rw [e,e,neg_mul_neg]; simp [mul_comm]
  by_cases h : Cross p q r s
  · simp [bit,h,same.mp h]
  · simp [bit,h,mt same.mpr h]

lemma share_first (p q r : Point) : bit p q p r = 0 := by
  simp [bit,Cross,det]

lemma share_last (p q r : Point) : bit p q r q = 0 := by
  simp [bit,Cross,det,mul_comm]

lemma split_pairs (f : Fin l → Fin l → ℕ) (h : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) =
    ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
      (f p.1 p.2 + f p.2 p.1) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have e : (∑ i, ∑ j, f i j) = ∑ i, ∑ j,
      ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with a|rfl|a
    · simp [a,not_lt.mpr a.le]
    · simp [h]
    · simp [a,not_lt.mpr a.le]
  rw [e]
  simp only [ite_add_zero, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

def pairs {I J : Type} [Fintype I] [Fintype J]
    (a : I → Point × Point) (b : J → Point × Point) : ℕ :=
  ∑ i, ∑ j, bit (a i).1 (a i).2 (b j).1 (b j).2

lemma pairs_symm {I J : Type} [Fintype I] [Fintype J]
    (a : I → Point × Point) (b : J → Point × Point) : pairs a b = pairs b a := by
  unfold pairs
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => bit_swap _ _ _ _

def join (a : Fin l → Point) (b : Fin m → Point) (p : Fin l × Fin m) := (a p.1,b p.2)

lemma repeated (a : Fin l → Point) (b : Fin m → Point) (c : Fin n → Point) :
    pairs (join a b) (join a c) = block₃ a b c := by
  simp only [pairs, join,Fintype.sum_prod_type,block₃]
  have eq (i : Fin l) : (∑ j, ∑ k, ∑ t, bit (a i) (b j) (a k) (c t)) =
      ∑ k, ∑ j, ∑ t, bit (a i) (b j) (a k) (c t) := Finset.sum_comm
  simp_rw [eq]
  rw [split_pairs (fun i k => ∑ j, ∑ t, bit (a i) (b j) (a k) (c t)) (by simp [share_first])]
  simp only [Finset.sum_add_distrib]

lemma mixed (a : Fin l → Point) (b : Fin m → Point) (c : Fin n → Point) :
    pairs (join a b) (join c a) = block₃ a b c := by
  rw [← repeated]
  simp only [pairs,join,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => bit_rev _ _ _ _

lemma double (a : Fin l → Point) (b : Fin m → Point) :
    pairs (join a b) (join a b) = 2 * block₂ a b := by
  rw [repeated]
  unfold block₂ block₃
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  rw [split_pairs (fun j k => bit (a p.1) (b j) (a p.2) (b k) + bit (a p.2) (b j) (a p.1) (b k))
    (by simp [share_last]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [bit_swap (a p.2) (b q.1), bit_swap (a p.2) (b q.2)]
  ring

def segment (f : Place l m n) (e : Edge l m n) : Point × Point :=
  (f (ends e).1, f (ends e).2)

theorem ordered_count (f : Place l m n) :
    pairs (segment f) (segment f) = 2 * count f := by
  let a := fun i => f (.inl i)
  let b := fun j => f (.inr (.inl j))
  let c := fun k => f (.inr (.inr k))
  let A := join a b
  let B := join b c
  let C := join c a
  have expand : pairs (segment f) (segment f) =
      (pairs A A + (pairs B A + pairs C A)) +
      ((pairs A B + (pairs B B + pairs C B)) +
      (pairs A C + (pairs B C + pairs C C))) := by
    simp only [pairs, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  rw [expand,pairs_symm A B,pairs_symm B C,pairs_symm C A]
  dsimp only [A,B,C,count]
  rw [double,double,double,mixed,mixed,mixed]
  dsimp only [a,b,c]
  ring

end
end Harborth.Upper
end
