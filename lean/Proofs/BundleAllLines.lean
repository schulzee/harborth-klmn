import BundleAllPoly

/-! Card 160, §2. The first two indices are the powers on the bundle
axis. The last two indices are the powers on its sides. -/
namespace Harborth.EvenStage.BundleAll
open Finset OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {m n r s N A B H : ℕ}

structure Bundle (D : Data K r s) (N : ℕ) where
  axis : Fin N ↪ Fin r
  sides : Sides s
  cross : ∀ p q, p < q → ∀ i j, sides.before i j → D.bit (axis p) i (axis q) j = true
  rev : ∀ p q, p < q → ∀ i j, sides.before i j → D.bit (axis q) j (axis p) i = true

def Crossing (D : Data K r s) (J : Array4 K m n) : Prop :=
  ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    val J (D.x p) (D.x q) (D.u i) (D.u j) = 0

def slice (J : Array4 K m n) (h : I m) (y : K) (k l : I n) :=
  series (fun j => J h j k l) y

lemma expand (J : Array4 K m n) (x y u v : K) :
    val J x y u v = series (fun h => grid (slice J h y) u v) x := by
  simp only [OrderOne.Shift.val,series,grid,slice,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => arg 2; ext k; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma slice_cap (J : Array4 K m n) (h : I m)
    (cap : ∀ j k l, J h j k l ≠ 0 → k.val ≤ A ∧ l.val ≤ B)
    (y : K) (k l : I n) (ne : slice J h y k l ≠ 0) : k.val ≤ A ∧ l.val ≤ B := by
  by_contra bad
  apply ne
  unfold slice series
  exact sum_eq_zero fun j _ => by
    simp only [show J h j k l = 0 by by_contra nz; exact bad (cap j k l nz),zero_mul]

lemma line {D : Data K r s} (J : Array4 K m n) (cross : Crossing D J) (h : I m)
    (top : ∀ i j k l, J i j k l ≠ 0 → i.val ≤ h.val)
    (q : Fin r) (i j : Fin s) (ne : i ≠ j)
    (f : Fin (h.val+1) ↪ Fin r)
    (nodes : ∀ p, f p ≠ q ∧ D.bit (f p) i q j = true) :
    grid (slice J h (D.x q)) (D.u i) (D.u j) = 0 := by
  apply interpolate (A:=h.val) (D.hx.comp f.injective)
    (fun t => grid (slice J t (D.x q)) (D.u i) (D.u j)) _ univ (by simp) _ h
  · intro t ht
    have z (w k l) : J t w k l = 0 := by
      by_contra nz;exact ht.not_ge (top _ _ _ _ nz)
    simp [grid,slice,series,z]
  intro p _
  exact (expand J _ _ _ _).symm.trans (cross _ _ _ _ (nodes p).1 ne (nodes p).2)

def lower {q : Fin N} (hq : H ≤ q.val) : Fin H ↪ Fin N :=
  ⟨fun i => ⟨i.val,by omega⟩,fun _ _ e => Fin.ext (congrArg (@Fin.val N) e)⟩

def upper {q : Fin N} (hq : q.val + H < N) : Fin H ↪ Fin N :=
  ⟨fun i => ⟨q.val+1+i.val,by omega⟩,fun i j e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

lemma ends {D : Data K r s} (U : Bundle D N) (J : Array4 K m n) (cross : Crossing D J)
    (h : I m) (top : ∀ i j k l, J i j k l ≠ 0 → i.val ≤ h.val)
    (cap : ∀ j k l, J h j k l ≠ 0 → k.val ≤ A ∧ l.val ≤ B)
    (size : A+B+3 ≤ U.sides.size) (q : Fin N)
    (heavy : h.val+1 ≤ q.val ∨ q.val + (h.val+1) < N) :
    ∀ k l, slice J h (D.x (U.axis q)) k l = 0 := by
  rcases heavy with lo|hi
  · apply triangular D.hu _ (slice_cap J h cap _) U.sides size
    intro i j ij
    apply line J cross h top _ _ _ (fun e => ij.2.ne (congrArg U.sides.pos e)) ((lower lo).trans U.axis)
    intro p
    have lt : lower lo p < q := Fin.lt_def.mpr (p.isLt.trans_le lo)
    exact ⟨U.axis.injective.ne lt.ne,U.cross _ _ lt i j ij⟩
  let P := slice J h (D.x (U.axis q))
  have tr : ∀ k l, P l k = 0 := by
    apply triangular (A:=B) (B:=A) D.hu (fun k l => P l k)
      (fun k l z => (slice_cap J h cap _ l k z).symm) U.sides (by omega)
    intro i j ij
    rw [← grid_swap P]
    apply line J cross h top _ _ _ (fun e => ij.2.ne (congrArg U.sides.pos e.symm)) ((upper hi).trans U.axis)
    intro p
    have lt : q < upper hi p := Fin.lt_def.mpr (show q.val < q.val+1+p.val by omega)
    exact ⟨U.axis.injective.ne lt.ne.symm,U.rev _ _ lt i j ij⟩
  exact fun k l => tr l k

#print axioms ends
end
end Harborth.EvenStage.BundleAll
