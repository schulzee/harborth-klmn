import Mathlib
import Harborth.Tools.Formula
import Harborth.Tools.Detectors
import Harborth.Tools.Balanced
import Harborth.Tools.Moments
import Harborth.Tables.Cycles
import Harborth.UpperBound.Placement
import Harborth.UpperBound.GeneralPosition
import Harborth.UpperBound.Segments
import Harborth.UpperBound.AffineArcs
import Harborth.Tables.Field
import Harborth.Count.Common.Slot
import Harborth.Count.Odd.Steps
import Harborth.OddGrid.Final
import Harborth.OneGrid.OddSpace.Zero
import Harborth.OneGrid.OddSpace.LiftBuild
import Harborth.OneGrid.OddSpace.Tagged
import Harborth.Count.Even.Samples
import Harborth.EvenGrid.Complete
import Harborth.Count.Odd.Equal
import Harborth.OddGrid.Admissible
import Harborth.Count.Pairs.Paired
import Harborth.OneGrid.SecondSpace.GridFinal

/-!
# Bipartite tables, and the bounds for large parts
Tables with (B1) on `K_{m,n}` have at least `Z m n` crossings (`bipB1_lower`): `cor:bipeven` for an
even part, `prop:model` for two odd parts. Rotation of the parts and the merge of two parts of a
tripartite table. The bound for tripartite tables with large parts. Paper: `cor:bip`, `thm:main`.
-/

namespace Harborth.Tables
open Finset Harborth Harborth.Formula
open Harborth.Common (F A)
open scoped Classical
noncomputable section

/-- Bipartite `(B1)` table on `K_{m,n}`. -/
structure BipB1 (m n : ℕ) where
  bit : (Fin m × Fin n) → (Fin m × Fin n) → F
  diag : ∀ e, bit e e = 1
  inc : ∀ e d, e ≠ d → ¬ Bip.Indep e d → bit e d + bit d e = 1
  sep : ∀ e d, Bip.Indep e d → bit e d = bit d e
  cycles : ∀ x y : (Fin m × Fin n) → F,
    (∀ i, ∑ j, x (i, j) = 0) → (∀ j, ∑ i, x (i, j) = 0) →
    (∀ i, ∑ j, y (i, j) = 0) → (∀ j, ∑ i, y (i, j) = 0) →
    ∑ e, ∑ d, x e * y d * bit e d = 0

namespace BipB1
variable {m n : ℕ}

def crossings (B : BipB1 m n) : ℕ :=
  (∑ e, ∑ d, if Bip.Indep e d ∧ B.bit e d = 1 then 1 else 0) / 2

lemma two_mul_crossings (B : BipB1 m n) :
    2 * B.crossings = ∑ e, ∑ d, if Bip.Indep e d ∧ B.bit e d = 1 then 1 else 0 := by
  let f (e d : Fin m × Fin n) : ℕ := if Bip.Indep e d ∧ B.bit e d = 1 then 1 else 0
  have hsym : ∀ e d, f e d = f d e := by
    intro e d
    by_cases h : Bip.Indep e d
    · have h' : Bip.Indep d e := ⟨h.1.symm, h.2.symm⟩
      by_cases hb : B.bit e d = 1 <;> simp [f, h, h', B.sep e d h, hb]
    · have h' : ¬ Bip.Indep d e := fun k => h ⟨k.1.symm, k.2.symm⟩
      simp [f, h, h']
  have hdiag : ∀ e, f e e = 0 := fun e => by simp [f, Bip.Indep]
  have heven : Even (∑ e, ∑ d, f e d) := by
    let p := Finset.univ.filter (fun z : (Fin m × Fin n) × (Fin m × Fin n) =>
      z.1.1 < z.2.1 ∨ (z.1.1 = z.2.1 ∧ z.1.2 < z.2.2))
    let S := ∑ z ∈ p, f z.1 z.2
    refine ⟨S, ?_⟩
    have hsum : (∑ e, ∑ d, f e d) =
        ∑ e, ∑ d, ((if e.1 < d.1 ∨ (e.1 = d.1 ∧ e.2 < d.2) then f e d else 0) +
                   (if d.1 < e.1 ∨ (d.1 = e.1 ∧ d.2 < e.2) then f e d else 0)) := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
      rcases lt_trichotomy e.1 d.1 with h1 | h1 | h1
      · simp [h1, not_lt.mpr h1.le, h1.ne, h1.ne']
      · rcases lt_trichotomy e.2 d.2 with h2 | h2 | h2
        · simp [h1, h2, not_lt.mpr h2.le]
        · have : e = d := Prod.ext h1 h2
          subst this; simp [hdiag]
        · simp [h1, h2, not_lt.mpr h2.le]
      · simp [h1, not_lt.mpr h1.le, h1.ne, h1.ne']
    rw [hsum]
    simp only [Finset.sum_add_distrib]
    have hA : (∑ e, ∑ d, if e.1 < d.1 ∨ (e.1 = d.1 ∧ e.2 < d.2) then f e d else 0) = S := by
      simp [S, p, Finset.sum_filter, Fintype.sum_prod_type]
    have hB : (∑ e, ∑ d, if d.1 < e.1 ∨ (d.1 = e.1 ∧ d.2 < e.2) then f e d else 0) = S := by
      rw [Finset.sum_comm]
      simpa only [hsym] using hA
    rw [hA, hB]
  obtain ⟨k, hk⟩ := heven
  unfold crossings
  change 2 * ((∑ e, ∑ d, f e d) / 2) = ∑ e, ∑ d, f e d
  omega

def transpose (B : BipB1 m n) : BipB1 n m where
  bit e d := B.bit (e.2, e.1) (d.2, d.1)
  diag e := B.diag _
  inc e d ne ni := B.inc _ _ (fun h => ne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
    (fun h => ni ⟨h.2, h.1⟩)
  sep e d h := B.sep _ _ ⟨h.2, h.1⟩
  cycles x y xr xc yr yc := by
    let x' (e : Fin m × Fin n) := x (e.2, e.1)
    let y' (e : Fin m × Fin n) := y (e.2, e.1)
    have h := B.cycles x' y' xc xr yc yr
    rw [← (Equiv.prodComm (Fin m) (Fin n)).sum_comp]
    simp_rw [← (Equiv.prodComm (Fin m) (Fin n)).sum_comp]
    exact h

lemma transpose_crossings (B : BipB1 m n) : B.transpose.crossings = B.crossings := by
  unfold crossings
  congr 1
  rw [← (Equiv.prodComm (Fin m) (Fin n)).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← (Equiv.prodComm (Fin m) (Fin n)).sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hi : Bip.Indep e.swap d.swap ↔ Bip.Indep e d := by simp [Bip.Indep, and_comm]
  by_cases h : Bip.Indep e d ∧ B.bit e d = 1
  · simp [transpose, hi, h]
  · simp [transpose, hi, h]

/-- Restriction of `BipB1 m (n+1)` by deleting column `k : Fin (n+1)`. -/
def deleteCol (B : BipB1 m (n + 1)) (k : Fin (n + 1)) : BipB1 m n where
  bit e d := B.bit (e.1, k.succAbove e.2) (d.1, k.succAbove d.2)
  diag e := B.diag _
  inc e d ne ni := B.inc _ _
    (fun h => ne (Prod.ext (Prod.mk.inj h).1 (k.succAbove_right_injective (Prod.mk.inj h).2)))
    (fun h => ni ⟨h.1, fun h2 => h.2 (congrArg k.succAbove h2)⟩)
  sep e d h := B.sep _ _ ⟨h.1, k.succAbove_right_injective.ne h.2⟩
  cycles x y xr xc yr yc := by
    let ext (z : Fin m × Fin n → F) (e : Fin m × Fin (n + 1)) : F :=
      ∑ j : Fin n, if k.succAbove j = e.2 then z (e.1, j) else 0
    have hext_r (z : Fin m × Fin n → F) (hr : ∀ i, ∑ j, z (i, j) = 0) (i : Fin m) :
        ∑ j : Fin (n + 1), ext z (i, j) = 0 := by
      simp only [ext]; rw [Finset.sum_comm]; simp [hr]
    have hext_c (z : Fin m × Fin n → F) (hc : ∀ j, ∑ i, z (i, j) = 0) (j : Fin (n + 1)) :
        ∑ i : Fin m, ext z (i, j) = 0 := by
      simp only [ext]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs <;> simp [hc]
    have hext_sum (z : Fin m × Fin n → F) (g : Fin m × Fin (n + 1) → F) :
        ∑ e, ext z e * g e = ∑ e, z e * g (e.1, k.succAbove e.2) := by
      simp only [ext, Fintype.sum_prod_type, Finset.sum_mul, ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp
    have h := B.cycles (ext x) (ext y) (hext_r x xr) (hext_c x xc) (hext_r y yr) (hext_c y yc)
    simp only [mul_assoc, ← Finset.mul_sum, hext_sum] at h
    simpa only [mul_assoc, ← Finset.mul_sum] using h

lemma deleteCol_double_count (B : BipB1 m (n + 1)) (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1), (B.deleteCol k).crossings = (n - 1) * B.crossings := by
  have h2 : 2 * (∑ k : Fin (n + 1), (B.deleteCol k).crossings) = 2 * ((n - 1) * B.crossings) := by
    rw [Finset.mul_sum, show 2 * ((n - 1) * B.crossings) = (n - 1) * (2 * B.crossings) by ring,
      two_mul_crossings]
    simp_rw [two_mul_crossings]
    have each (k : Fin (n + 1)) :
        (∑ e : Fin m × Fin n, ∑ d : Fin m × Fin n,
          if Bip.Indep e d ∧ (B.deleteCol k).bit e d = 1 then 1 else 0) =
        ∑ e : Fin m × Fin (n + 1), ∑ d : Fin m × Fin (n + 1),
          if e.2 ≠ k ∧ d.2 ≠ k ∧ Bip.Indep e d ∧ B.bit e d = 1 then 1 else 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succAbove _ k]
      have hz1 : (∑ x : Fin m, ∑ y : Fin (n + 1),
          if k ≠ k ∧ y ≠ k ∧ Bip.Indep (i, k) (x, y) ∧ B.bit (i, k) (x, y) = 1 then 1 else 0) = 0 := by
        simp
      rw [hz1, zero_add]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => ?_
      rw [Fin.sum_univ_succAbove _ k]
      have hz2 : (if k.succAbove j ≠ k ∧ k ≠ k ∧ Bip.Indep (i, k.succAbove j) (i', k) ∧
          B.bit (i, k.succAbove j) (i', k) = 1 then 1 else 0) = 0 := by simp
      rw [hz2, zero_add]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hi : Bip.Indep (i, k.succAbove j) (i', k.succAbove j') ↔ Bip.Indep (i, j) (i', j') := by
        simp [Bip.Indep, k.succAbove_right_injective.eq_iff]
      by_cases h : Bip.Indep (i, j) (i', j') ∧ B.bit (i, k.succAbove j) (i', k.succAbove j') = 1
      · simp [deleteCol, Fin.succAbove_ne, hi, h]
      · simp [deleteCol, Fin.succAbove_ne, hi, h]
    simp_rw [each]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, e]
      rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : Bip.Indep e d ∧ B.bit e d = 1
    · rw [if_pos h, mul_one]
      have hcard : (Finset.univ.filter fun k : Fin (n + 1) => e.2 ≠ k ∧ d.2 ≠ k).card = n - 1 := by
        have hsub : (Finset.univ.filter fun k : Fin (n + 1) => e.2 ≠ k ∧ d.2 ≠ k) =
            (Finset.univ \ ({e.2, d.2} : Finset (Fin (n + 1)))) := by
          ext k; simp [ne_comm]
        rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair h.1.2]
        omega
      rw [← hcard, Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : e.2 ≠ k ∧ d.2 ≠ k <;> simp [h, hk]
    · simp [h]
  omega

/-- Hanani–Tutte parity theorem for `K_{3,3}` `(B1)` tables: uses only 2 four-cycle pairs,
3 row-0 incident equations, and disjoint symmetry equations. -/
theorem k33_odd (B : BipB1 3 3) : B.crossings % 2 = 1 := by
  let rect (a1 a2 b1 b2 : Fin 3) : Fin 3 × Fin 3 → F :=
    Pi.single (a1, b1) 1 + Pi.single (a1, b2) 1 + Pi.single (a2, b1) 1 + Pi.single (a2, b2) 1
  have rect_r (a1 a2 b1 b2 : Fin 3) (i : Fin 3) : ∑ j : Fin 3, rect a1 a2 b1 b2 (i, j) = 0 := by
    simp only [rect, Pi.add_apply, Pi.single_apply, Prod.mk.injEq, Finset.sum_add_distrib]
    have s1 (a : Fin 3) (b : Fin 3) : (∑ j : Fin 3, if i = a ∧ j = b then (1 : F) else 0) =
        if i = a then 1 else 0 := by
      by_cases hi : i = a <;> simp [hi]
    rw [s1, s1, s1, s1]
    have h1 := CharTwo.add_self_eq_zero (if i = a1 then (1 : F) else 0)
    have h2 := CharTwo.add_self_eq_zero (if i = a2 then (1 : F) else 0)
    calc _ = ((if i = a1 then (1 : F) else 0) + (if i = a1 then 1 else 0)) +
             ((if i = a2 then (1 : F) else 0) + (if i = a2 then 1 else 0)) := by abel
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := by simp
  have rect_c (a1 a2 b1 b2 : Fin 3) (j : Fin 3) : ∑ i : Fin 3, rect a1 a2 b1 b2 (i, j) = 0 := by
    simp only [rect, Pi.add_apply, Pi.single_apply, Prod.mk.injEq, Finset.sum_add_distrib]
    have s1 (a : Fin 3) (b : Fin 3) : (∑ i : Fin 3, if i = a ∧ j = b then (1 : F) else 0) =
        if j = b then 1 else 0 := by
      by_cases hj : j = b <;> simp [hj]
    rw [s1, s1, s1, s1]
    have h1 := CharTwo.add_self_eq_zero (if j = b1 then (1 : F) else 0)
    have h2 := CharTwo.add_self_eq_zero (if j = b2 then (1 : F) else 0)
    calc _ = ((if j = b1 then (1 : F) else 0) + (if j = b1 then 1 else 0)) +
             ((if j = b2 then (1 : F) else 0) + (if j = b2 then 1 else 0)) := by abel
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := by simp
  have apply_rect (a1 a2 b1 b2 : Fin 3) (g : Fin 3 × Fin 3 → F) :
      ∑ e, rect a1 a2 b1 b2 e * g e = g (a1, b1) + g (a1, b2) + g (a2, b1) + g (a2, b2) := by
    simp [rect, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have h03 := B.cycles (rect 0 1 0 1) (rect 0 2 0 2)
    (rect_r 0 1 0 1) (rect_c 0 1 0 1) (rect_r 0 2 0 2) (rect_c 0 2 0 2)
  have h12 := B.cycles (rect 0 1 0 2) (rect 0 2 0 1)
    (rect_r 0 1 0 2) (rect_c 0 1 0 2) (rect_r 0 2 0 1) (rect_c 0 2 0 1)
  simp_rw [mul_assoc, ← Finset.mul_sum, apply_rect] at h03 h12
  have hi0 : B.bit (0, 0) (0, 1) + B.bit (0, 1) (0, 0) = 1 :=
    B.inc _ _ (by simp) (by simp [Bip.Indep])
  have hi1 : B.bit (0, 0) (0, 2) + B.bit (0, 2) (0, 0) = 1 :=
    B.inc _ _ (by simp) (by simp [Bip.Indep])
  have hi2 : B.bit (0, 1) (0, 2) + B.bit (0, 2) (0, 1) = 1 :=
    B.inc _ _ (by simp) (by simp [Bip.Indep])
  have s01 : B.bit (1, 1) (0, 0) = B.bit (0, 0) (1, 1) := B.sep _ _ (by simp [Bip.Indep])
  have s02 : B.bit (1, 2) (0, 0) = B.bit (0, 0) (1, 2) := B.sep _ _ (by simp [Bip.Indep])
  have s03 : B.bit (2, 1) (0, 0) = B.bit (0, 0) (2, 1) := B.sep _ _ (by simp [Bip.Indep])
  have s04 : B.bit (2, 2) (0, 0) = B.bit (0, 0) (2, 2) := B.sep _ _ (by simp [Bip.Indep])
  have s05 : B.bit (1, 0) (0, 1) = B.bit (0, 1) (1, 0) := B.sep _ _ (by simp [Bip.Indep])
  have s06 : B.bit (1, 2) (0, 1) = B.bit (0, 1) (1, 2) := B.sep _ _ (by simp [Bip.Indep])
  have s07 : B.bit (2, 0) (0, 1) = B.bit (0, 1) (2, 0) := B.sep _ _ (by simp [Bip.Indep])
  have s08 : B.bit (2, 2) (0, 1) = B.bit (0, 1) (2, 2) := B.sep _ _ (by simp [Bip.Indep])
  have s09 : B.bit (1, 0) (0, 2) = B.bit (0, 2) (1, 0) := B.sep _ _ (by simp [Bip.Indep])
  have s10 : B.bit (1, 1) (0, 2) = B.bit (0, 2) (1, 1) := B.sep _ _ (by simp [Bip.Indep])
  have s11 : B.bit (2, 0) (0, 2) = B.bit (0, 2) (2, 0) := B.sep _ _ (by simp [Bip.Indep])
  have s12 : B.bit (2, 1) (0, 2) = B.bit (0, 2) (2, 1) := B.sep _ _ (by simp [Bip.Indep])
  have s13 : B.bit (2, 1) (1, 0) = B.bit (1, 0) (2, 1) := B.sep _ _ (by simp [Bip.Indep])
  have s14 : B.bit (2, 2) (1, 0) = B.bit (1, 0) (2, 2) := B.sep _ _ (by simp [Bip.Indep])
  have s15 : B.bit (2, 0) (1, 1) = B.bit (1, 1) (2, 0) := B.sep _ _ (by simp [Bip.Indep])
  have s16 : B.bit (2, 2) (1, 1) = B.bit (1, 1) (2, 2) := B.sep _ _ (by simp [Bip.Indep])
  have s17 : B.bit (2, 0) (1, 2) = B.bit (1, 2) (2, 0) := B.sep _ _ (by simp [Bip.Indep])
  have s18 : B.bit (2, 1) (1, 2) = B.bit (1, 2) (2, 1) := B.sep _ _ (by simp [Bip.Indep])
  have h2F : (2 : F) = 0 := by decide
  have hsum_F :
      B.bit (0, 0) (1, 1) + B.bit (0, 0) (1, 2) + B.bit (0, 0) (2, 1) + B.bit (0, 0) (2, 2) +
      B.bit (0, 1) (1, 0) + B.bit (0, 1) (1, 2) + B.bit (0, 1) (2, 0) + B.bit (0, 1) (2, 2) +
      B.bit (0, 2) (1, 0) + B.bit (0, 2) (1, 1) + B.bit (0, 2) (2, 0) + B.bit (0, 2) (2, 1) +
      B.bit (1, 0) (2, 1) + B.bit (1, 0) (2, 2) + B.bit (1, 1) (2, 0) + B.bit (1, 1) (2, 2) +
      B.bit (1, 2) (2, 0) + B.bit (1, 2) (2, 1) = 1 := by
    simp only [s01, s02, s05, s06, s09, s10] at h03 h12
    linear_combination h03 + h12 - hi0 - hi1 - hi2 -
      (B.bit (0, 0) (0, 0) + B.bit (0, 0) (2, 0) + B.bit (1, 0) (0, 0) + B.bit (1, 0) (2, 0) + 2) * h2F
  have hcount_eq : (B.crossings : F) =
      B.bit (0, 0) (1, 1) + B.bit (0, 0) (1, 2) + B.bit (0, 0) (2, 1) + B.bit (0, 0) (2, 2) +
      B.bit (0, 1) (1, 0) + B.bit (0, 1) (1, 2) + B.bit (0, 1) (2, 0) + B.bit (0, 1) (2, 2) +
      B.bit (0, 2) (1, 0) + B.bit (0, 2) (1, 1) + B.bit (0, 2) (2, 0) + B.bit (0, 2) (2, 1) +
      B.bit (1, 0) (2, 1) + B.bit (1, 0) (2, 2) + B.bit (1, 1) (2, 0) + B.bit (1, 1) (2, 2) +
      B.bit (1, 2) (2, 0) + B.bit (1, 2) (2, 1) := by
    have hnat : B.crossings =
        (if B.bit (0, 0) (1, 1) = 1 then 1 else 0) + (if B.bit (0, 0) (1, 2) = 1 then 1 else 0) +
        (if B.bit (0, 0) (2, 1) = 1 then 1 else 0) + (if B.bit (0, 0) (2, 2) = 1 then 1 else 0) +
        (if B.bit (0, 1) (1, 0) = 1 then 1 else 0) + (if B.bit (0, 1) (1, 2) = 1 then 1 else 0) +
        (if B.bit (0, 1) (2, 0) = 1 then 1 else 0) + (if B.bit (0, 1) (2, 2) = 1 then 1 else 0) +
        (if B.bit (0, 2) (1, 0) = 1 then 1 else 0) + (if B.bit (0, 2) (1, 1) = 1 then 1 else 0) +
        (if B.bit (0, 2) (2, 0) = 1 then 1 else 0) + (if B.bit (0, 2) (2, 1) = 1 then 1 else 0) +
        (if B.bit (1, 0) (2, 1) = 1 then 1 else 0) + (if B.bit (1, 0) (2, 2) = 1 then 1 else 0) +
        (if B.bit (1, 1) (2, 0) = 1 then 1 else 0) + (if B.bit (1, 1) (2, 2) = 1 then 1 else 0) +
        (if B.bit (1, 2) (2, 0) = 1 then 1 else 0) + (if B.bit (1, 2) (2, 1) = 1 then 1 else 0) := by
      have h2 := two_mul_crossings B
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Bip.Indep] at h2
      have ne01 : (0 : Fin 3) ≠ 1 := by decide
      have ne02 : (0 : Fin 3) ≠ 2 := by decide
      have ne12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [ne_eq, ne01, ne02, ne12, ne01.symm, ne02.symm, ne12.symm,
        not_false_eq_true, not_true_eq_false, true_and, and_true, false_and, and_false,
        ↓reduceIte, add_zero, zero_add] at h2
      rw [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16, s17, s18] at h2
      omega
    have toF : ∀ z : F, ((if z = 1 then 1 else 0 : ℕ) : F) = z := by decide
    rw [hnat]
    simp only [Nat.cast_add, toF]
  have hf1 : (B.crossings : F) = 1 := hcount_eq.trans hsum_F
  rw [← Nat.mod_add_div B.crossings 2] at hf1
  push_cast at hf1
  rw [h2F, zero_mul, add_zero] at hf1
  rcases Nat.mod_two_eq_zero_or_one B.crossings with h | h
  · rw [h] at hf1; simp at hf1
  · exact h

/-- Convert a bipartite `(B1)` table with even first part `2*a` to `Common.BipTable a (Fin n)`. -/
def toEvenBipTable {a n : ℕ} (B : BipB1 (2 * a) n) : Common.BipTable a (Fin n) where
  R e d := B.bit e d
  incident i p q h := B.inc (p, i) (q, i) (by simp [h]) (by simp [Bip.Indep])
  separate i j p q h1 h2 := B.sep (p, i) (q, j) ⟨h2, h1⟩
  cycles x y xr xc yr yc := B.cycles x y xr xc yr yc

lemma toEvenBipTable_count {a n : ℕ} (B : BipB1 (2 * a) n) :
    B.toEvenBipTable.count = (B.crossings : ℤ) := by
  have h2 : 2 * B.toEvenBipTable.count = 2 * (B.crossings : ℤ) := by
    rw [show (2 : ℤ) * (B.crossings : ℤ) = ((2 * B.crossings : ℕ) : ℤ) by push_cast; ring,
      two_mul_crossings]
    unfold Common.BipTable.count Common.BipTable.oneWay
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Fintype.sum_prod_type, Finset.card_filter]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs =>
      enter [2, i]
      enter [2, p]
      rw [Finset.sum_comm]
    conv_rhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [two_mul]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [Bip.Indep]
    · simp only [hij, Ne.symm hij, if_false, toEvenBipTable]
      conv_lhs =>
        rhs
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Bip.Indep, hij, ne_eq, not_false_eq_true, and_true]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hs := B.sep (p, i) (q, j) ⟨hpq, hij⟩
        rcases lt_or_gt_of_ne hpq with h | h <;> by_cases hb : B.bit (p, i) (q, j) = 1 <;>
          simp [hpq, h, not_lt.mpr h.le, hs, hb]
  omega

/-- Purely combinatorial universal `(B1)` table on `K_{l,m,n}` (parabola chord formula):
no real numbers or geometry needed. -/
private def vertexCode {l m n : ℕ} : Vertex l m n → ℕ
  | .inl i => i.val
  | .inr (.inl j) => l + j.val
  | .inr (.inr k) => l + m + k.val

private lemma vertexCode_inj {l m n : ℕ} : Function.Injective (@vertexCode l m n) := by
  rintro (i | (j | k)) (i' | (j' | k')) h <;> simp [vertexCode] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext h)
  · omega
  · omega
  · omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h)

private def edgeLo {l m n : ℕ} (e : Edge l m n) : ℕ :=
  min (vertexCode (ends e).1) (vertexCode (ends e).2)

private def edgeHi {l m n : ℕ} (e : Edge l m n) : ℕ :=
  max (vertexCode (ends e).1) (vertexCode (ends e).2)

private lemma edgeLo_lt_edgeHi {l m n : ℕ} (e : Edge l m n) : edgeLo e < edgeHi e :=
  min_lt_max.mpr (vertexCode_inj.ne (Straight.diff_ends e))

private def baseAbove {l m n : ℕ} (x : ℕ) (f : Edge l m n) : F :=
  if x = edgeHi f then 1 else 0

private def baseBelow {l m n : ℕ} (x : ℕ) (f : Edge l m n) : F :=
  if edgeLo f < x ∧ x < edgeHi f then 1 else 0

private def baseBit {l m n : ℕ} (e f : Edge l m n) : F :=
  (baseAbove (vertexCode (ends e).1) f + baseAbove (vertexCode (ends e).2) f) +
  (baseBelow (vertexCode (ends f).1) e + baseBelow (vertexCode (ends f).2) e)

private lemma baseBit_alt {l m n : ℕ} (e f : Edge l m n) :
    baseBit e f =
      (baseAbove (edgeLo e) f + baseAbove (edgeHi e) f) +
      (baseBelow (edgeLo f) e + baseBelow (edgeHi f) e) := by
  have swap_add (g : ℕ → F) (a b : ℕ) : g a + g b = g (min a b) + g (max a b) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  unfold baseBit edgeLo edgeHi
  rw [swap_add (fun x => baseAbove x f), swap_add (fun x => baseBelow x e)]

/-- Purely algebraic `(B1)` table on `K_{l,m,n}` for any `l, m, n : ℕ`. -/
def baseB1 (l m n : ℕ) : Chains.Pencil.Strip.B1 F l m n where
  bit := baseBit
  diag e := by
    rw [baseBit_alt]
    have hlt := edgeLo_lt_edgeHi e
    simp [baseAbove, baseBelow, hlt.ne]
  adj e f ne nsep := by
    rw [baseBit_alt e f, baseBit_alt f e]
    have he := edgeLo_lt_edgeHi e
    have hf := edgeLo_lt_edgeHi f
    have hneq : ¬ (edgeLo e = edgeLo f ∧ edgeHi e = edgeHi f) := by
      rintro ⟨h1, h2⟩
      have hset : ({vertexCode (ends e).1, vertexCode (ends e).2} : Finset ℕ) =
          {vertexCode (ends f).1, vertexCode (ends f).2} := by
        have pair_eq (a b : ℕ) : ({a, b} : Finset ℕ) = {min a b, max a b} := by
          rcases le_total a b with h | h
          · rw [min_eq_left h, max_eq_right h]
          · rw [min_eq_right h, max_eq_left h, Finset.pair_comm]
        rw [pair_eq (vertexCode (ends e).1), pair_eq (vertexCode (ends f).1),
          show min _ _ = edgeLo e from rfl, show max _ _ = edgeHi e from rfl,
          show min _ _ = edgeLo f from rfl, show max _ _ = edgeHi f from rfl, h1, h2]
      have h1mem : vertexCode (ends e).1 ∈ ({vertexCode (ends f).1, vertexCode (ends f).2} : Finset ℕ) :=
        hset ▸ by simp
      have h2mem : vertexCode (ends e).2 ∈ ({vertexCode (ends f).1, vertexCode (ends f).2} : Finset ℕ) :=
        hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, vertexCode_inj.eq_iff] at h1mem h2mem
      rcases h1mem with a | a <;> rcases h2mem with b | b
      · exact Straight.diff_ends e (a.trans b.symm)
      · exact ne (Straight.ends_inj (Prod.ext a b))
      · exact Straight.no_reverse e f a b
      · exact Straight.diff_ends e (a.trans b.symm)
    have hshare : edgeLo e = edgeLo f ∨ edgeLo e = edgeHi f ∨ edgeHi e = edgeLo f ∨ edgeHi e = edgeHi f := by
      have touch : (ends e).1 = (ends f).1 ∨ (ends e).1 = (ends f).2 ∨
          (ends e).2 = (ends f).1 ∨ (ends e).2 = (ends f).2 := by
        unfold Independent at nsep; tauto
      have me : vertexCode (ends e).1 = edgeLo e ∨ vertexCode (ends e).1 = edgeHi e := by
        unfold edgeLo edgeHi; rcases le_total (vertexCode (ends e).1) (vertexCode (ends e).2) with h | h
        · left; exact (min_eq_left h).symm
        · right; exact (max_eq_left h).symm
      have me2 : vertexCode (ends e).2 = edgeLo e ∨ vertexCode (ends e).2 = edgeHi e := by
        unfold edgeLo edgeHi; rcases le_total (vertexCode (ends e).1) (vertexCode (ends e).2) with h | h
        · right; exact (max_eq_right h).symm
        · left; exact (min_eq_right h).symm
      have mf : vertexCode (ends f).1 = edgeLo f ∨ vertexCode (ends f).1 = edgeHi f := by
        unfold edgeLo edgeHi; rcases le_total (vertexCode (ends f).1) (vertexCode (ends f).2) with h | h
        · left; exact (min_eq_left h).symm
        · right; exact (max_eq_left h).symm
      have mf2 : vertexCode (ends f).2 = edgeLo f ∨ vertexCode (ends f).2 = edgeHi f := by
        unfold edgeLo edgeHi; rcases le_total (vertexCode (ends f).1) (vertexCode (ends f).2) with h | h
        · right; exact (max_eq_right h).symm
        · left; exact (min_eq_right h).symm
      rcases touch with h | h | h | h <;> have h' := congrArg vertexCode h <;> omega
    unfold baseAbove baseBelow
    split_ifs <;> first | omega | decide
  disjoint e f sep := by
    rw [baseBit_alt e f, baseBit_alt f e]
    have he := edgeLo_lt_edgeHi e
    have hf := edgeLo_lt_edgeHi f
    have hdisj : edgeLo e ≠ edgeLo f ∧ edgeLo e ≠ edgeHi f ∧ edgeHi e ≠ edgeLo f ∧ edgeHi e ≠ edgeHi f := by
      obtain ⟨s1, s2, s3, s4⟩ := sep
      have c1 := vertexCode_inj.ne s1; have c2 := vertexCode_inj.ne s2
      have c3 := vertexCode_inj.ne s3; have c4 := vertexCode_inj.ne s4
      unfold edgeLo edgeHi
      rcases le_total (vertexCode (ends e).1) (vertexCode (ends e).2) with a | a <;>
        rcases le_total (vertexCode (ends f).1) (vertexCode (ends f).2) with b | b <;>
        simp [a, b, c1, c2, c3, c4]
    unfold baseAbove baseBelow
    split_ifs <;> first | omega | decide
  products x y hx hy := by
    have hcast : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by decide
    have hsplit :
        (∑ e, ∑ f, x e * y f * baseBit e f) =
        (∑ e, ∑ f, x e * y f * (baseAbove (vertexCode (ends e).1) f +
          baseAbove (vertexCode (ends e).2) f)) +
        (∑ e, ∑ f, x e * y f * (baseBelow (vertexCode (ends f).1) e +
          baseBelow (vertexCode (ends f).2) e)) := by
      simp only [baseBit, mul_add, Finset.sum_add_distrib]
    simp only [hcast]
    rw [hsplit]
    have h1 : (∑ e, ∑ f, x e * y f * (baseAbove (vertexCode (ends e).1) f +
        baseAbove (vertexCode (ends e).2) f)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      have := Cycles.annihilate hx (fun v => baseAbove (vertexCode v) f)
      calc
        ∑ e, x e * y f * (baseAbove (vertexCode (ends e).1) f + baseAbove (vertexCode (ends e).2) f)
          = y f * ∑ e, x e * (baseAbove (vertexCode (ends e).1) f + baseAbove (vertexCode (ends e).2) f) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
        _ = y f * 0 := by rw [this]
        _ = 0 := mul_zero _
    have h2 : (∑ e, ∑ f, x e * y f * (baseBelow (vertexCode (ends f).1) e +
        baseBelow (vertexCode (ends f).2) e)) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      have := Cycles.annihilate hy (fun v => baseBelow (vertexCode v) e)
      calc
        ∑ f, x e * y f * (baseBelow (vertexCode (ends f).1) e + baseBelow (vertexCode (ends f).2) e)
          = x e * ∑ f, y f * (baseBelow (vertexCode (ends f).1) e + baseBelow (vertexCode (ends f).2) e) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
        _ = x e * 0 := by rw [this]
        _ = 0 := mul_zero _
    rw [h1, h2, add_zero]

/-- Purely algebraic `(B1)` extension: extends ANY `BipB1 m n` (`0 < m, 0 < n`) to a
tripartite `(B1)` table on `K_{m,n,1}` whose grid restriction equals `B.bit` identically. -/
def extend (B : BipB1 m n) (hm : 0 < m) (hn : 0 < n) : Chains.Pencil.Strip.B1 F m n 1 := by
  let R0 := baseB1 m n 1
  let a0 : Fin m := ⟨0, hm⟩
  let b0 : Fin n := ⟨0, hn⟩
  let pi : Edge m n 1 → (Fin m × Fin n) → F
    | .inl g => Pi.single g 1
    | .inr (.inl (j, _)) => Pi.single (a0, j) 1
    | .inr (.inr (_, i)) => if i = a0 then 0 else Pi.single (a0, b0) 1 + Pi.single (i, b0) 1
  let D (g h : Fin m × Fin n) : F := B.bit g h + R0.bit (.inl g) (.inl h)
  have hD_diag (g : Fin m × Fin n) : D g g = 0 := by
    simp [D, B.diag, R0.diag, CharTwo.add_self_eq_zero]
  have hD_symm (g h : Fin m × Fin n) : D g h = D h g := by
    by_cases heq : g = h
    · rw [heq]
    by_cases hind : Bip.Indep g h
    · have hsep : Independent (n := 1) (.inl g) (.inl h) := by
        simp [Independent, ends, hind.1, hind.2]
      simp [D, B.sep g h hind, R0.disjoint _ _ hsep]
    · have hnsep : ¬ Independent (n := 1) (.inl g) (.inl h) := by
        simpa [Independent, ends, Bip.Indep] using hind
      have hb := B.inc g h heq hind
      have hr := R0.adj (.inl g) (.inl h) (by simp [heq]) hnsep
      have hsum : D g h + D h g = 0 := by
        unfold D
        calc (B.bit g h + R0.bit (.inl g) (.inl h)) + (B.bit h g + R0.bit (.inl h) (.inl g))
            = (B.bit g h + B.bit h g) + (R0.bit (.inl g) (.inl h) + R0.bit (.inl h) (.inl g)) := by abel
          _ = 1 + 1 := by rw [hb, hr]
          _ = 0 := by decide
      exact CharTwo.add_eq_zero.mp hsum
  have hD_quad (v : Fin m × Fin n → F) : ∑ g, ∑ h, v g * v h * D g h = 0 := by
    have hpair (g h : Fin m × Fin n) : v g * v h * D g h = v h * v g * D h g := by
      rw [hD_symm g h]; ring
    let ord (g h : Fin m × Fin n) : Prop := g.1 < h.1 ∨ (g.1 = h.1 ∧ g.2 < h.2)
    have hsplit : (∑ g, ∑ h, v g * v h * D g h) =
        (∑ g, ∑ h, if ord g h then v g * v h * D g h else 0) +
        (∑ g, ∑ h, if ord h g then v g * v h * D g h else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rcases lt_trichotomy g.1 h.1 with c1 | c1 | c1
      · simp [ord, c1, c1.ne, c1.ne', c1.not_gt]
      · rcases lt_trichotomy g.2 h.2 with c2 | c2 | c2
        · simp [ord, c1, c2, c2.not_gt]
        · have : g = h := Prod.ext c1 c2
          subst this; simp [ord, hD_diag]
        · simp [ord, c1, c2, c2.not_gt]
      · simp [ord, c1, c1.ne, c1.ne', c1.not_gt]
    rw [hsplit]
    have hcomm : (∑ g, ∑ h, if ord h g then v g * v h * D g h else 0) =
        ∑ g, ∑ h, if ord g h then v g * v h * D g h else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      simp only [hpair h g]
    rw [hcomm]
    exact CharTwo.add_self_eq_zero _
  have sum_single_r (p i : Fin m) (q : Fin n) :
      (∑ j : Fin n, (Pi.single (p, q) (1 : F) : Fin m × Fin n → F) (i, j)) =
      if i = p then 1 else 0 := by
    by_cases h : i = p
    · subst h; simp [Pi.single_apply]
    · simp [Pi.single_apply, h]
  have sum_single_c (p : Fin m) (q j : Fin n) :
      (∑ i : Fin m, (Pi.single (p, q) (1 : F) : Fin m × Fin n → F) (i, j)) =
      if j = q then 1 else 0 := by
    by_cases h : j = q
    · subst h; simp [Pi.single_apply]
    · simp [Pi.single_apply, h]
  have hpi_r (e : Edge m n 1) (i : Fin m) :
      ∑ j : Fin n, pi e (i, j) =
        (if (ends e).1 = .inl i ∨ ((ends e).1 = .inr (.inr 0) ∧ i = a0) then 1 else 0) +
        (if (ends e).2 = .inl i ∨ ((ends e).2 = .inr (.inr 0) ∧ i = a0) then 1 else 0) := by
    rcases e with ⟨p, q⟩ | (⟨q, t⟩ | ⟨t, p⟩)
    · simp only [pi, ends, sum_single_r, Sum.inl.injEq, reduceCtorEq, false_and, or_false,
        if_false, add_zero]
      by_cases h : i = p <;> simp [h, eq_comm]
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      simp only [pi, ends, sum_single_r, Sum.inr.injEq, reduceCtorEq, false_or, false_and,
        true_and, ↓reduceIte, zero_add]
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      by_cases hp : p = a0
      · subst hp
        simp only [pi, ends, ↓reduceIte, Pi.zero_apply, Finset.sum_const_zero,
          reduceCtorEq, true_and, false_or, Sum.inl.injEq, false_and, or_false]
        by_cases h : i = a0
        · subst h; simp; decide
        · simp [h, Ne.symm h]
      · simp only [pi, ends, hp, ↓reduceIte, Pi.add_apply, Finset.sum_add_distrib,
          sum_single_r, reduceCtorEq, true_and, false_or, Sum.inl.injEq, false_and, or_false]
        by_cases h : i = p <;> simp [h, eq_comm]
  have hpi_c (e : Edge m n 1) (j : Fin n) :
      ∑ i : Fin m, pi e (i, j) =
        (if (ends e).1 = .inr (.inl j) then 1 else 0) +
        (if (ends e).2 = .inr (.inl j) then 1 else 0) := by
    rcases e with ⟨p, q⟩ | (⟨q, t⟩ | ⟨t, p⟩)
    · simp only [pi, ends, sum_single_c, reduceCtorEq, if_false, zero_add, Sum.inr.injEq, Sum.inl.injEq]
      by_cases h : j = q <;> simp [h, eq_comm]
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      simp only [pi, ends, sum_single_c, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false, add_zero]
      by_cases h : j = q <;> simp [h, eq_comm]
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      by_cases hp : p = a0
      · simp [pi, ends, hp]
      · simp only [pi, ends, hp, ↓reduceIte, Pi.add_apply, Finset.sum_add_distrib,
          sum_single_c, Sum.inr.injEq, reduceCtorEq, add_zero, CharTwo.add_self_eq_zero]
  have hpush_cycle (x : Edge m n 1 → F)
      (hx : Cycles.cycle Chains.PL.first Chains.PL.lastV x) :
      (∀ i, ∑ j, (∑ e, x e * pi e (i, j)) = 0) ∧ (∀ j, ∑ i, (∑ e, x e * pi e (i, j)) = 0) := by
    constructor
    · intro i
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hpi_r]
      by_cases hi : i = a0
      · subst hi
        have h1 : (∑ e, if (ends e).1 = .inl a0 then x e else 0) +
            (∑ e, if (ends e).2 = .inl a0 then x e else 0) = 0 := hx (.inl a0)
        have h2 : (∑ e, if (ends e).1 = .inr (.inr 0) then x e else 0) +
            (∑ e, if (ends e).2 = .inr (.inr 0) then x e else 0) = 0 := hx (.inr (.inr 0))
        have disj (s : Edge m n 1 → Vertex m n 1) :
            (∑ e, x e * if s e = .inl a0 ∨ s e = .inr (.inr 0) then 1 else 0) =
            (∑ e, if s e = .inl a0 then x e else 0) + (∑ e, if s e = .inr (.inr 0) then x e else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rcases eq_or_ne (s e) (.inl a0) with a | a <;> rcases eq_or_ne (s e) (.inr (.inr 0)) with b | b
          · rw [a] at b; simp at b
          · simp [a]
          · simp [b]
          · simp [a, b]
        simp only [and_true, mul_add, Finset.sum_add_distrib]
        rw [disj (fun e => (ends e).1), disj (fun e => (ends e).2)]
        linear_combination h1 + h2
      · have h1 : (∑ e, if (ends e).1 = .inl i then x e else 0) +
            (∑ e, if (ends e).2 = .inl i then x e else 0) = 0 := hx (.inl i)
        simp only [hi, and_false, or_false, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
        exact h1
    · intro j
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hpi_c]
      have h1 : (∑ e, if (ends e).1 = .inr (.inl j) then x e else 0) +
          (∑ e, if (ends e).2 = .inr (.inl j) then x e else 0) = 0 := hx (.inr (.inl j))
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
      exact h1
  have hD_cycles (u v : Fin m × Fin n → F)
      (ur : ∀ i, ∑ j, u (i, j) = 0) (uc : ∀ j, ∑ i, u (i, j) = 0)
      (vr : ∀ i, ∑ j, v (i, j) = 0) (vc : ∀ j, ∑ i, v (i, j) = 0) :
      ∑ g, ∑ h, u g * v h * D g h = 0 := by
    have hB := B.cycles u v ur uc vr vc
    let pad (z : Fin m × Fin n → F) : Edge m n 1 → F
      | .inl g => z g
      | .inr _ => 0
    have hpad (z : Fin m × Fin n → F) (zr : ∀ i, ∑ j, z (i, j) = 0) (zc : ∀ j, ∑ i, z (i, j) = 0) :
        Cycles.cycle Chains.PL.first Chains.PL.lastV (pad z) := by
      rintro (i | (j | k))
      · simp [pad, Chains.PL.first, Chains.PL.lastV, ends, Fintype.sum_sum_type,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]; simpa using zr i
      · simp [pad, Chains.PL.first, Chains.PL.lastV, ends, Fintype.sum_sum_type,
          Fintype.sum_prod_type, zc j]
      · simp [pad, Chains.PL.first, Chains.PL.lastV, ends, Fintype.sum_sum_type]
    have hR := R0.products (pad u) (pad v) (hpad u ur uc) (hpad v vr vc)
    have hcast : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by decide
    simp only [hcast, Fintype.sum_sum_type, pad, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at hR
    simp only [D, mul_add, Finset.sum_add_distrib, hB, hR, add_zero]
  refine
    { bit := fun e f => R0.bit e f + ∑ g, ∑ h, pi e g * pi f h * D g h
      diag := fun e => by rw [R0.diag e, hD_quad (pi e), add_zero]
      adj := fun e f ne nsep => by
        have hsym : (∑ g, ∑ h, pi e g * pi f h * D g h) = ∑ g, ∑ h, pi f g * pi e h * D g h := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
          rw [hD_symm h g]; ring
        rw [← hsym]
        have hr := R0.adj e f ne nsep
        have ht := CharTwo.add_self_eq_zero (∑ g, ∑ h, pi e g * pi f h * D g h)
        calc (R0.bit e f + ∑ g, ∑ h, pi e g * pi f h * D g h) +
              (R0.bit f e + ∑ g, ∑ h, pi e g * pi f h * D g h)
            = (R0.bit e f + R0.bit f e) + ((∑ g, ∑ h, pi e g * pi f h * D g h) +
                (∑ g, ∑ h, pi e g * pi f h * D g h)) := by abel
          _ = 1 + 0 := by rw [hr, ht]
          _ = 1 := by simp
      disjoint := fun e f sep => by
        rw [R0.disjoint e f sep]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
        rw [hD_symm h g]; ring
      products := fun x y hx hy => by
        have hcast : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by decide
        simp only [hcast, mul_add, Finset.sum_add_distrib]
        have hR := R0.products x y hx hy
        simp only [hcast] at hR
        rw [hR, zero_add]
        have hrearr :
            (∑ e, ∑ f, x e * y f * ∑ g, ∑ h, pi e g * pi f h * D g h) =
            ∑ g, ∑ h, (∑ e, x e * pi e g) * (∑ f, y f * pi f h) * D g h := by
          trans (∑ e, ∑ g, ∑ f, ∑ h, x e * pi e g * (y f * pi f h) * D g h)
          · refine Finset.sum_congr rfl fun e _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ =>
              Finset.sum_congr rfl fun h _ => by ring
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          trans (∑ e, ∑ h, ∑ f, x e * pi e g * (y f * pi f h) * D g h)
          · refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hrearr]
        obtain ⟨xr, xc⟩ := hpush_cycle x hx
        obtain ⟨yr, yc⟩ := hpush_cycle y hy
        exact hD_cycles _ _ xr xc yr yc }

lemma extend_grid (B : BipB1 m n) (hm : 0 < m) (hn : 0 < n) (g h : Fin m × Fin n) :
    (B.extend hm hn).bit (.inl g) (.inl h) = B.bit g h := by
  dsimp only [extend]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [add_comm (B.bit g h), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

lemma extend_odd_crossings {a b : ℕ} (B : BipB1 (2 * a + 1) (2 * b + 1)) :
    (OddGrid.crossings (B.extend (by omega) (by omega))).card = B.crossings := by
  have h2 : 2 * (OddGrid.crossings (B.extend (by omega) (by omega))).card =
      2 * B.crossings := by
    rw [two_mul_crossings]
    unfold OddGrid.crossings
    rw [Finset.card_filter, Fintype.sum_prod_type, two_mul]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [extend_grid, extend_grid]
    by_cases h : Bip.Indep e d
    · have hs := B.sep e d h
      rcases lt_or_gt_of_ne h.1 with c | c <;> by_cases hb : B.bit e d = 1 <;>
        simp [h, h.2, h.2.symm, c, c.not_gt, hs, hb]
    · have heq : e.1 = d.1 ∨ e.2 = d.2 := by unfold Bip.Indep at h; tauto
      rcases heq with heq | heq <;> simp [h, heq]
  omega

private theorem bipB1_even_left {a n : ℕ} (ha : 2 ≤ a) (hn : 0 < n) (B : BipB1 (2 * a) n) :
    Z (2 * a) n ≤ B.crossings := by
  let K := FractionRing (MvPolynomial (A a) F)
  let φ := IsScalarTower.toAlgHom F (MvPolynomial (A a) F) K
  let x : A a → K := fun p => φ (MvPolynomial.X p)
  have hx : AlgebraicIndependent F x :=
    (MvPolynomial.algebraicIndependent_X _ _).map' (IsFractionRing.injective _ _)
  let r0 : A a := ⟨0, by omega⟩
  have hr0 : Transcendental F (x r0) := hx.transcendental r0
  let y : Fin n → K := fun j => (x r0) ^ j.val
  have hy : Function.Injective y := by
    intro i j h
    have eq : (Polynomial.X : Polynomial F) ^ i.val = Polynomial.X ^ j.val := by
      apply (transcendental_iff_injective.mp hr0)
      simpa [y] using h
    exact Fin.ext (by simpa using congrArg Polynomial.natDegree eq)
  let : Nonempty (A a) := ⟨r0⟩
  let : Infinite K := Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (A a) F) K)
  have h := B.toEvenBipTable.estimate x y ha hx hy ⟨0, hn⟩
  have hle := h.1.trans h.2
  rw [Fintype.card_fin, toEvenBipTable_count] at hle
  have hZ : ((Z (2 * a) n : ℕ) : ℤ) ≤ (B.crossings : ℤ) := by
    unfold Z; push_cast; linarith
  exact_mod_cast hZ

theorem bipB1_lower (m n : ℕ) (B : BipB1 m n) : Z m n ≤ B.crossings := by
  by_cases hm : m ≤ 2
  · interval_cases m <;> simp [Z, z]
  by_cases hn : n ≤ 2
  · interval_cases n <;> simp [Z, z]
  rcases Nat.even_or_odd m with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hm' : m = 2 * a := by omega
    subst hm'
    exact bipB1_even_left (by omega) (by omega) B
  rcases Nat.even_or_odd n with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hn' : n = 2 * b := by omega
    subst hn'
    rw [Z, mul_comm, ← Z, ← B.transpose_crossings]
    exact bipB1_even_left (by omega) (by omega) B.transpose
  subst ha; subst hb
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hb1 : b = 1
    · subst hb1
      have hodd := B.k33_odd
      have hZ : Z (2 * 1 + 1) (2 * 1 + 1) = 1 := by decide
      rw [hZ]
      omega
    · have hb2 : 2 ≤ b := by omega
      have hdel := B.deleteCol_double_count (by omega : 1 ≤ 2 * b)
      have heach : ∀ k : Fin (2 * b + 1), b * (b - 1) ≤ (B.deleteCol k).crossings := by
        intro k
        have h := bipB1_even_left hb2 (by omega : 0 < 3) (B.deleteCol k).transpose
        rw [transpose_crossings] at h
        have hZ : Z (2 * b) 3 = b * (b - 1) := by
          unfold Z z
          rw [show 2 * b / 2 = b by omega, show (2 * b - 1) / 2 = b - 1 by omega]
          norm_num
        omega
      have hsum : (2 * b + 1) * (b * (b - 1)) ≤ ∑ k : Fin (2 * b + 1), (B.deleteCol k).crossings := by
        calc (2 * b + 1) * (b * (b - 1))
            = ∑ _k : Fin (2 * b + 1), b * (b - 1) := by simp
          _ ≤ ∑ k : Fin (2 * b + 1), (B.deleteCol k).crossings :=
              Finset.sum_le_sum fun k _ => heach k
      rw [hdel] at hsum
      have hZ : Z (2 * 1 + 1) (2 * b + 1) = b * b := by
        unfold Z z
        rw [show (2 * b + 1) / 2 = b by omega, show (2 * b + 1 - 1) / 2 = b by omega]
        norm_num
      rw [hZ]
      have hstrict : (2 * b - 1) * (b * b - 1) < (2 * b - 1) * B.crossings := by
        have h1 : (2 * b - 1) * (b * b - 1) + (b - 1) = (2 * b + 1) * (b * (b - 1)) := by
          zify [show 1 ≤ 2 * b by omega, show 1 ≤ b * b by nlinarith, show 1 ≤ b by omega]
          ring
        omega
      have hlt : b * b - 1 < B.crossings := (Nat.mul_lt_mul_left (by omega : 0 < 2 * b - 1)).mp hstrict
      omega
  by_cases hb1 : b = 1
  · subst hb1
    have ha2 : 2 ≤ a := by omega
    rw [Z, mul_comm, ← Z, ← B.transpose_crossings]
    have hdel := B.transpose.deleteCol_double_count (by omega : 1 ≤ 2 * a)
    have heach : ∀ k : Fin (2 * a + 1), a * (a - 1) ≤ (B.transpose.deleteCol k).crossings := by
      intro k
      have h := bipB1_even_left ha2 (by omega : 0 < 3) (B.transpose.deleteCol k).transpose
      rw [transpose_crossings] at h
      have hZ : Z (2 * a) 3 = a * (a - 1) := by
        unfold Z z
        rw [show 2 * a / 2 = a by omega, show (2 * a - 1) / 2 = a - 1 by omega]
        norm_num
      omega
    have hsum : (2 * a + 1) * (a * (a - 1)) ≤ ∑ k : Fin (2 * a + 1), (B.transpose.deleteCol k).crossings := by
      calc (2 * a + 1) * (a * (a - 1))
          = ∑ _k : Fin (2 * a + 1), a * (a - 1) := by simp
        _ ≤ ∑ k : Fin (2 * a + 1), (B.transpose.deleteCol k).crossings :=
            Finset.sum_le_sum fun k _ => heach k
    rw [hdel] at hsum
    have hZ : Z (2 * 1 + 1) (2 * a + 1) = a * a := by
      unfold Z z
      rw [show (2 * a + 1) / 2 = a by omega, show (2 * a + 1 - 1) / 2 = a by omega]
      norm_num
    rw [hZ]
    have hstrict : (2 * a - 1) * (a * a - 1) < (2 * a - 1) * B.transpose.crossings := by
      have h1 : (2 * a - 1) * (a * a - 1) + (a - 1) = (2 * a + 1) * (a * (a - 1)) := by
        zify [show 1 ≤ 2 * a by omega, show 1 ≤ a * a by nlinarith, show 1 ≤ a by omega]
        ring
      omega
    have hlt : a * a - 1 < B.transpose.crossings := (Nat.mul_lt_mul_left (by omega : 0 < 2 * a - 1)).mp hstrict
    omega
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  let E := B.extend (by omega) (by omega)
  have hgrid := OddPairs.singleGrid ha2 hb2 E
  have hcost : 0 ≤ OddPairs.cost E 0 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hex : 0 ≤ OddGrid.excess E := hcost.trans hgrid
  unfold OddGrid.excess at hex
  rw [extend_odd_crossings] at hex
  have hZ : ((Z (2 * a + 1) (2 * b + 1) : ℕ) : ℤ) = (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
    unfold Z
    push_cast
    rw [OddGrid.odd_z, OddGrid.odd_z]
  exact_mod_cast (show ((Z (2 * a + 1) (2 * b + 1) : ℕ) : ℤ) ≤ (B.crossings : ℤ) by linarith)

end BipB1

section TripartiteB1
open Chains.Pencil

private def rotV {l m n : ℕ} : Vertex l m n ≃ Vertex m n l where
  toFun | .inl i => .inr (.inr i) | .inr (.inl j) => .inl j | .inr (.inr k) => .inr (.inl k)
  invFun | .inl j => .inr (.inl j) | .inr (.inl k) => .inr (.inr k) | .inr (.inr i) => .inl i
  left_inv := by rintro (i | (j | k)) <;> rfl
  right_inv := by rintro (j | (k | i)) <;> rfl

private def rotE {l m n : ℕ} : Edge l m n ≃ Edge m n l where
  toFun | .inl (i, j) => .inr (.inr (i, j)) | .inr (.inl (j, k)) => .inl (j, k) | .inr (.inr (k, i)) => .inr (.inl (k, i))
  invFun | .inl (j, k) => .inr (.inl (j, k)) | .inr (.inl (k, i)) => .inr (.inr (k, i)) | .inr (.inr (i, j)) => .inl (i, j)
  left_inv := by rintro (⟨i, j⟩ | (⟨j, k⟩ | ⟨k, i⟩)) <;> rfl
  right_inv := by rintro (⟨j, k⟩ | (⟨k, i⟩ | ⟨i, j⟩)) <;> rfl

private lemma rot_ends {l m n : ℕ} (e : Edge l m n) :
    (ends (rotE e)).1 = rotV (ends e).1 ∧
    (ends (rotE e)).2 = rotV (ends e).2 := by
  rcases e with ⟨i, j⟩ | (⟨j, k⟩ | ⟨k, i⟩) <;> simp [rotE, rotV, ends]

private lemma rot_sep {l m n : ℕ} (e d : Edge l m n) :
    Independent (rotE e) (rotE d) ↔ Independent e d := by
  obtain ⟨he1, he2⟩ := rot_ends e
  obtain ⟨hd1, hd2⟩ := rot_ends d
  simp only [Independent, he1, he2, hd1, hd2, ne_eq, rotV.injective.eq_iff]

private lemma rot_sep_symm {l m n : ℕ} (e d : Edge m n l) :
    Independent (rotE.symm e) (rotE.symm d) ↔ Independent e d := by
  have h := rot_sep (rotE.symm e) (rotE.symm d)
  simpa only [Equiv.apply_symm_apply] using h.symm

def b1Rot {l m n : ℕ} (B : Strip.B1 F l m n) : Strip.B1 F m n l where
  bit e d := B.bit (rotE.symm e) (rotE.symm d)
  diag e := B.diag _
  adj e d ne nsep := B.adj _ _ (rotE.symm.injective.ne ne) (by simpa [rot_sep_symm] using nsep)
  disjoint e d sep := B.disjoint _ _ ((rot_sep_symm e d).mpr sep)
  products x y hx hy := by
    have hcast : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by decide
    simp only [hcast]
    have hcyc (z : Edge m n l → F)
        (hz : Cycles.cycle Chains.PL.first Chains.PL.lastV z) :
        Cycles.cycle Chains.PL.first Chains.PL.lastV (fun e => z (rotE e)) := by
      intro v
      have hv := hz (rotV v)
      have h1 : (∑ e : Edge m n l, if Chains.PL.first e = rotV v then z e else 0) =
          ∑ e : Edge l m n, if Chains.PL.first e = v then z (rotE e) else 0 := by
        rw [← Equiv.sum_comp rotE]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Chains.PL.first, (rot_ends e).1, rotV.injective.eq_iff]
      have h2 : (∑ e : Edge m n l, if Chains.PL.lastV e = rotV v then z e else 0) =
          ∑ e : Edge l m n, if Chains.PL.lastV e = v then z (rotE e) else 0 := by
        rw [← Equiv.sum_comp rotE]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Chains.PL.lastV, (rot_ends e).2, rotV.injective.eq_iff]
      rw [← h1, ← h2]
      exact hv
    have hp := B.products (fun e => x (rotE e)) (fun e => y (rotE e)) (hcyc x hx) (hcyc y hy)
    simp only [hcast] at hp
    rw [← Equiv.sum_comp rotE]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans hp
    rw [← Equiv.sum_comp rotE]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Equiv.symm_apply_apply]

lemma b1Rot_fullCount {l m n : ℕ} (B : Strip.B1 F l m n) :
    OddGrid.fullCount (b1Rot B) = OddGrid.fullCount B := by
  unfold OddGrid.fullCount
  congr 1
  rw [← Equiv.sum_comp rotE]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp rotE]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : Independent e d ∧ B.bit e d = 1 <;> simp [b1Rot, rot_sep, h]

/-- Restrict a tripartite `(B1)` table on `K_{l,m,n}` to the merged bipartite subgraph
`K_{l+m, n}` formed by all edges incident to the third part. -/
def b1Merge12 {l m n : ℕ} (B : Strip.B1 F l m n) : BipB1 (l + m) n := by
  let idx : Fin (l + m) ≃ Fin l ⊕ Fin m := finSumFinEquiv.symm
  let emb (p : Fin (l + m) × Fin n) : Edge l m n :=
    match idx p.1 with
    | .inl i => .inr (.inr (p.2, i))
    | .inr j => .inr (.inl (j, p.2))
  have hemb_inj : Function.Injective emb := by
    intro ⟨u, k⟩ ⟨v, k'⟩ h
    dsimp only [emb] at h
    split at h <;> split at h <;> simp at h
    · exact Prod.ext (idx.injective (by simp_all)) h.1
    · exact Prod.ext (idx.injective (by simp_all)) h.2
  have hemb_sep (p q : Fin (l + m) × Fin n) : Independent (emb p) (emb q) ↔ Bip.Indep p q := by
    dsimp only [emb]
    cases hu : idx p.1 with
    | inl i =>
      cases hv : idx q.1 with
      | inl i' =>
        have hne : p.1 ≠ q.1 ↔ i ≠ i' := by rw [← idx.injective.ne_iff, hu, hv]; simp
        simp [Independent, ends, Bip.Indep, hne, and_comm]
      | inr j' =>
        have hne : p.1 ≠ q.1 := by intro h; rw [h, hv] at hu; simp at hu
        simp [Independent, ends, Bip.Indep, hne]
    | inr j =>
      cases hv : idx q.1 with
      | inl i' =>
        have hne : p.1 ≠ q.1 := by intro h; rw [h, hv] at hu; simp at hu
        simp [Independent, ends, Bip.Indep, hne]
      | inr j' =>
        have hne : p.1 ≠ q.1 ↔ j ≠ j' := by rw [← idx.injective.ne_iff, hu, hv]; simp
        simp [Independent, ends, Bip.Indep, hne]
  refine
    { bit := fun p q => B.bit (emb p) (emb q)
      diag := fun p => B.diag _
      inc := fun p q ne ni => B.adj _ _ (hemb_inj.ne ne) (by simpa [hemb_sep] using ni)
      sep := fun p q hi => B.disjoint _ _ ((hemb_sep p q).mpr hi)
      cycles := fun x y xr xc yr yc => by
        let pad (z : Fin (l + m) × Fin n → F) (e : Edge l m n) : F :=
          match e with
          | .inl _ => 0
          | .inr (.inl (j, k)) => z (idx.symm (.inr j), k)
          | .inr (.inr (k, i)) => z (idx.symm (.inl i), k)
        have hpad_sum (z : Fin (l + m) × Fin n → F) (g : Edge l m n → F) :
            ∑ e, pad z e * g e = ∑ p, z p * g (emb p) := by
          have h1 : (∑ e, pad z e * g e) =
              (∑ j : Fin m, ∑ k : Fin n, z (idx.symm (.inr j), k) * g (.inr (.inl (j, k)))) +
              (∑ k : Fin n, ∑ i : Fin l, z (idx.symm (.inl i), k) * g (.inr (.inr (k, i)))) := by
            simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pad]
          rw [h1, Finset.sum_comm (f := fun k i => z (idx.symm (.inl i), k) * g (.inr (.inr (k, i)))),
            add_comm]
          rw [Fintype.sum_prod_type, ← idx.symm.sum_comp, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            simp [emb]
          · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            simp [emb]
        have hpad_cyc (z : Fin (l + m) × Fin n → F)
            (zr : ∀ u, ∑ k, z (u, k) = 0) (zc : ∀ k, ∑ u, z (u, k) = 0) :
            Cycles.cycle Chains.PL.first Chains.PL.lastV (pad z) := by
          rintro (i | (j | k))
          · simp [Chains.PL.first, Chains.PL.lastV, ends, pad,
              Fintype.sum_sum_type, Fintype.sum_prod_type, zr]
          · simp [Chains.PL.first, Chains.PL.lastV, ends, pad,
              Fintype.sum_sum_type, Fintype.sum_prod_type, zr]
          · have hck := zc k
            rw [← idx.symm.sum_comp, Fintype.sum_sum_type] at hck
            simp only [Chains.PL.first, Chains.PL.lastV, ends, pad,
              Fintype.sum_sum_type, Fintype.sum_prod_type, reduceCtorEq, ↓reduceIte,
              Finset.sum_const_zero, zero_add, add_zero, Sum.inr.injEq, Finset.sum_ite_eq',
              Finset.mem_univ]
            rw [Finset.sum_comm]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact hck
        have hcast : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by decide
        have hp := B.products (pad x) (pad y) (hpad_cyc x xr xc) (hpad_cyc y yr yc)
        simp only [hcast, mul_assoc, ← Finset.mul_sum, hpad_sum] at hp
        simpa only [mul_assoc, ← Finset.mul_sum] using hp }

lemma b1Merge12_le_fullCount {l m n : ℕ} (B : Strip.B1 F l m n) :
    (b1Merge12 B).crossings ≤ OddGrid.fullCount B := by
  unfold BipB1.crossings OddGrid.fullCount
  apply Nat.div_le_div_right
  let idx : Fin (l + m) ≃ Fin l ⊕ Fin m := finSumFinEquiv.symm
  let emb (p : Fin (l + m) × Fin n) : Edge l m n :=
    match idx p.1 with
    | .inl i => .inr (.inr (p.2, i))
    | .inr j => .inr (.inl (j, p.2))
  have hemb_inj : Function.Injective emb := by
    intro ⟨u, k⟩ ⟨v, k'⟩ h
    dsimp only [emb] at h
    split at h <;> split at h <;> simp at h
    · exact Prod.ext (idx.injective (by simp_all)) h.1
    · exact Prod.ext (idx.injective (by simp_all)) h.2
  have hemb_sep (p q : Fin (l + m) × Fin n) : Independent (emb p) (emb q) ↔ Bip.Indep p q := by
    dsimp only [emb]
    cases hu : idx p.1 with
    | inl i =>
      cases hv : idx q.1 with
      | inl i' =>
        have hne : p.1 ≠ q.1 ↔ i ≠ i' := by rw [← idx.injective.ne_iff, hu, hv]; simp
        simp [Independent, ends, Bip.Indep, hne, and_comm]
      | inr j' =>
        have hne : p.1 ≠ q.1 := by intro h; rw [h, hv] at hu; simp at hu
        simp [Independent, ends, Bip.Indep, hne]
    | inr j =>
      cases hv : idx q.1 with
      | inl i' =>
        have hne : p.1 ≠ q.1 := by intro h; rw [h, hv] at hu; simp at hu
        simp [Independent, ends, Bip.Indep, hne]
      | inr j' =>
        have hne : p.1 ≠ q.1 ↔ j ≠ j' := by rw [← idx.injective.ne_iff, hu, hv]; simp
        simp [Independent, ends, Bip.Indep, hne]
  have hle :
      (∑ p : Fin (l + m) × Fin n, ∑ q : Fin (l + m) × Fin n,
        if Bip.Indep p q ∧ (b1Merge12 B).bit p q = 1 then 1 else 0) =
      ∑ p ∈ Finset.univ.image emb, ∑ q ∈ Finset.univ.image emb,
        if Independent p q ∧ B.bit p q = 1 then 1 else 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hbit : (b1Merge12 B).bit p q = B.bit (emb p) (emb q) := rfl
    by_cases h : Bip.Indep p q ∧ B.bit (emb p) (emb q) = 1 <;> simp [hbit, hemb_sep, h]
  rw [hle]
  refine (Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- Two even parts ≥ 4 and ANY third part `n ≥ 1` at the `(B1)` table level. -/
theorem two_even_B1 {a d n : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hn : 0 < n)
    (B : Strip.B1 F (2 * a) (2 * d) n) :
    H (2 * a) (2 * d) n ≤ OddGrid.fullCount B := by
  have hgap := EvenGrid.table_gap EvenGrid.cut_inputs ha hd B ⟨0, hn⟩
  have hgrid := EvenGrid.exact_grid ha hd (EvenGrid.grid ⟨0, hn⟩ B)
  omega

/-- Also covers `(0, m, n)`, `(1, 1, n)`, `(1, 2, n)`, and `(2, 2, n)` for all `m, n : ℕ`. -/
theorem tripB1_lower_small_merge {l m n : ℕ}
    (h : l = 0 ∨ (l = 1 ∧ m = 1) ∨ (l = 1 ∧ m = 2) ∨ (l = 2 ∧ m = 2))
    (B : Strip.B1 F l m n) :
    H l m n ≤ OddGrid.fullCount B := by
  have hZ := ((b1Merge12 B).bipB1_lower (l + m) n).trans (b1Merge12_le_fullCount B)
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [H, Z, z] using hZ
  · simp [H, z]
  · simpa [H, Z, z] using hZ
  · simpa [H, Z, z, mul_comm] using hZ

end TripartiteB1

end
end Harborth.Tables
