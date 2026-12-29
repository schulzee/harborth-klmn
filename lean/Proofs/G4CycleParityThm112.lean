/-
Harborth Conjecture — Theorem 1.12: The `g`-4-Cycle Parity Theorem (`G4CycleParityThm112.lean`)

Formalizes **Theorem 1.12** (`g4_cycle_parity_thm`, 100% pure mathematics, `[1-ref]` Astra 6.2)
for ALL `k ≥ 1` and EVERY `4k`-vertex tournament `T`:
  `F_k(T) ≡ 1 (mod 2)` (so every `4k`-vertex tournament contains an odd number, hence ≥ 1,
  of unordered `g`-4-cycles),
and connects it end-to-end with `Paper2/G4CycleParity.lean` to yield the unconditional
**Theorem 1.14(2)** (existence of a non-identical `g`-4-cycle for every `k ≥ 2`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import RedeiPfaffianHalving
import G4CycleParity

open scoped BigOperators

namespace Harborth.Paper2

/-! ### 0. Finite-Involution Parity Helper over `ZMod 2` -/

lemma zmod2_add_self' (x : ZMod 2) : x + x = 0 := by revert x; decide

lemma min'_congr {α : Type*} [LinearOrder α] {S T : Finset α} (h : S = T) (hS : S.Nonempty) :
    S.min' hS = T.min' (h ▸ hS) := by
  subst h; rfl

/-- Any sum over a finite set `S` admitting a fixed-point-free weight-preserving involution
vanishes in `ZMod 2`. -/
lemma sum_finset_eq_zero_of_fpf_inv {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset α) (f : α → ZMod 2) (ι : α → α)
    (hmem : ∀ x ∈ S, ι x ∈ S)
    (hinv : ∀ x ∈ S, ι (ι x) = x)
    (hfpf : ∀ x ∈ S, ι x ≠ x)
    (hpres : ∀ x ∈ S, f (ι x) = f x) :
    (∑ x ∈ S, f x) = 0 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let S₁ : Finset α := S.filter (fun x => (e x).1 < (e (ι x)).1)
  have hdisj : Disjoint S₁ (S₁.image ι) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
    simp only [S₁, Finset.mem_filter] at h1 hy
    rw [hinv y hy.1] at h1
    omega
  have hunion : S₁ ∪ S₁.image ι = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, S₁, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
      · exact hx
      · exact hmem y hy
    · intro hx
      by_cases hlt : (e x).1 < (e (ι x)).1
      · exact Or.inl ⟨hx, hlt⟩
      · right
        refine ⟨ι x, ⟨hmem x hx, ?_⟩, hinv x hx⟩
        rw [hinv x hx]
        have hne : (e x).1 ≠ (e (ι x)).1 := fun h => hfpf x hx (e.injective (Fin.ext h)).symm
        omega
  have hinj : Set.InjOn ι (S₁ : Set α) := fun x hx y hy h => by
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have := congrArg ι h
    rwa [hinv x hxS, hinv y hyS] at this
  calc
    (∑ x ∈ S, f x) = ∑ x ∈ S₁ ∪ S₁.image ι, f x := by rw [hunion]
    _ = (∑ x ∈ S₁, f x) + ∑ x ∈ S₁.image ι, f x := Finset.sum_union hdisj
    _ = (∑ x ∈ S₁, f x) + ∑ x ∈ S₁, f (ι x) := by rw [Finset.sum_image hinj]
    _ = (∑ x ∈ S₁, f x) + ∑ x ∈ S₁, f x := by
          congr 1; exact Finset.sum_congr rfl (fun x hx => hpres x (Finset.mem_filter.mp hx).1)
    _ = 0 := zmod2_add_self' _

/-! ### 1. `ZMod 4` Coloring Partitions & Compatible-Permutation Expansion -/

/-- The color class `c : ZMod 4` of a vertex coloring `col : Fin (4 * k) → ZMod 4`. -/
def colorClass {k : ℕ} (col : Fin (4 * k) → ZMod 4) (c : ZMod 4) : Finset (Fin (4 * k)) :=
  Finset.univ.filter (fun v => col v = c)

/-- Ordered 4-partitions of `Fin (4 * k)` into four `k`-element blocks, represented by balanced
colorings `col : Fin (4 * k) → ZMod 4`. -/
def ord4Part (k : ℕ) : Finset (Fin (4 * k) → ZMod 4) :=
  Finset.univ.filter (fun col => ∀ c : ZMod 4, (colorClass col c).card = k)

lemma mem_ord4Part {k : ℕ} {col : Fin (4 * k) → ZMod 4} :
    col ∈ ord4Part k ↔ ∀ c : ZMod 4, (colorClass col c).card = k := by
  simp [ord4Part]

lemma colorClass_nonempty {k : ℕ} (hk : 1 ≤ k) {col : Fin (4 * k) → ZMod 4}
    (hcol : col ∈ ord4Part k) (c : ZMod 4) : (colorClass col c).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := (mem_ord4Part.mp hcol) c
  rw [h, Finset.card_empty] at hc
  omega

/-- Canonical 4-partitions (modulo `D₄`): `col 0 = 0` and `min(B₁) < min(B₃)`. -/
def can4Part {k : ℕ} (hk : 1 ≤ k) : Finset (Fin (4 * k) → ZMod 4) :=
  (ord4Part k).filter (fun col =>
    col ⟨0, by omega⟩ = 0 ∧
    ∃ (h1 : (colorClass col 1).Nonempty) (h3 : (colorClass col 3).Nonempty),
      (colorClass col 1).min' h1 < (colorClass col 3).min' h3)

/-- Boolean orientation of the 4 cycle edges `(c, c + 1)`: `true` means `B_c → B_{c+1}`,
`false` means `B_{c+1} → B_c`. -/
def arcDir {n : ℕ} (T : Tournament (Fin n)) (b : Bool) (u v : Fin n) : ZMod 2 :=
  if b then T.adj u v else T.adj v u

/-- Even-parity orientations `b : ZMod 4 → Bool` (`b 0 ⊕ b 1 ⊕ b 2 ⊕ b 3 = false`, 8 elements). -/
def evenOri : Finset (ZMod 4 → Bool) :=
  Finset.univ.filter (fun b => xor (xor (b 0) (b 1)) (xor (b 2) (b 3)) = false)

/-- Odd-parity orientations `b : ZMod 4 → Bool` (`b 0 ⊕ b 1 ⊕ b 2 ⊕ b 3 = true`, 8 elements). -/
def oddOri : Finset (ZMod 4 → Bool) :=
  Finset.univ.filter (fun b => xor (xor (b 0) (b 1)) (xor (b 2) (b 3)) = true)

/-- Product of the 4 cyclic `blockDet`s for coloring `col` and edge-orientation `b`. -/
def prod4Det {k : ℕ} (T : Tournament (Fin (4 * k)))
    (col : Fin (4 * k) → ZMod 4) (b : ZMod 4 → Bool) : ZMod 2 :=
  ∏ c : ZMod 4, blockDet (Matrix.of (arcDir T (b c))) (colorClass col c) (colorClass col (c + 1))

/-- Product of the 4 `g`-indicators around a 4-partition `col`. -/
def g4Weight {k : ℕ} (T : Tournament (Fin (4 * k))) (col : Fin (4 * k) → ZMod 4) : ZMod 2 :=
  ∏ c : ZMod 4,
    (blockDet (Matrix.of T.adj) (colorClass col c) (colorClass col (c + 1)) +
     blockDet (Matrix.of (fun u v => T.adj v u)) (colorClass col c) (colorClass col (c + 1)))

/-- Relation between `g4Weight` and `gInd` from `G4CycleParity.lean`. -/
lemma g4Weight_eq_prod_gInd {k : ℕ} (T : Tournament (Fin (4 * k)))
    (col : Fin (4 * k) → ZMod 4) (hcol : col ∈ ord4Part k) :
    g4Weight T col =
      ∏ c : ZMod 4, gInd T (colorClass col c) (colorClass col (c + 1))
        ((mem_ord4Part.mp hcol) c) ((mem_ord4Part.mp hcol) (c + 1)) := by
  unfold g4Weight gInd
  refine Finset.prod_congr rfl (fun c _ => ?_)
  have hc1 := (mem_ord4Part.mp hcol) c
  have hc2 := (mem_ord4Part.mp hcol) (c + 1)
  let e1 : Fin k ≃ {x // x ∈ colorClass col c} := (colorClass col c).orderIsoOfFin hc1 |>.toEquiv
  let e2 : Fin k ≃ {x // x ∈ colorClass col (c + 1)} := (colorClass col (c + 1)).orderIsoOfFin hc2 |>.toEquiv
  have h1 : blockDet (Matrix.of T.adj) (colorClass col c) (colorClass col (c + 1)) =
      (Matrix.of (fun i j : Fin k => T.adj ((colorClass col c).orderIsoOfFin hc1 i).1
        ((colorClass col (c + 1)).orderIsoOfFin hc2 j).1)).det := by
    rw [blockDet_eq_det _ _ _ e1 e2]
    congr 1
  have h2 : blockDet (Matrix.of (fun u v => T.adj v u)) (colorClass col c) (colorClass col (c + 1)) =
      (Matrix.of (fun i j : Fin k => T.adj ((colorClass col (c + 1)).orderIsoOfFin hc2 i).1
        ((colorClass col c).orderIsoOfFin hc1 j).1)).det := by
    rw [blockDet_eq_det _ _ _ e1 e2, ← Matrix.det_transpose]
    congr 1
  rw [h1, h2]

/-- Canonical set of unordered `g`-4-cycles of a `4k`-vertex tournament `T`. -/
def g4Cycles {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) : Finset (Fin (4 * k) → ZMod 4) :=
  (can4Part hk).filter (fun col => g4Weight T col = 1)

lemma g4Cycles_card_zmod2 {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) :
    ((g4Cycles hk T).card : ZMod 2) = ∑ col ∈ can4Part hk, g4Weight T col := by
  rw [g4Cycles, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun col _ => ?_)
  generalize g4Weight T col = z
  revert z; decide

/-- Expanding `g4Weight` across the 16 orientations `b : ZMod 4 → Bool`. -/
lemma g4Weight_eq_sum_ori {k : ℕ} (T : Tournament (Fin (4 * k)))
    (col : Fin (4 * k) → ZMod 4) :
    g4Weight T col = ∑ b : ZMod 4 → Bool, prod4Det T col b := by
  unfold g4Weight prod4Det
  have hterm : ∀ c : ZMod 4,
      (blockDet (Matrix.of T.adj) (colorClass col c) (colorClass col (c + 1)) +
       blockDet (Matrix.of (fun u v => T.adj v u)) (colorClass col c) (colorClass col (c + 1))) =
      ∑ x : Bool, blockDet (Matrix.of (arcDir T x)) (colorClass col c) (colorClass col (c + 1)) := by
    intro c
    rw [Fintype.sum_bool]
    have htrue : Matrix.of (arcDir T true) = Matrix.of T.adj := by ext u v; rfl
    have hfalse : Matrix.of (arcDir T false) = Matrix.of (fun u v => T.adj v u) := by ext u v; rfl
    rw [htrue, hfalse]
  simp_rw [hterm]
  rw [Fintype.prod_sum]

/-- Permutations `σ : Perm (Fin (4 * k))` advancing `col` by `+1` everywhere. -/
def compatPerms {k : ℕ} (col : Fin (4 * k) → ZMod 4) : Finset (Equiv.Perm (Fin (4 * k))) :=
  Finset.univ.filter (fun σ => ∀ v : Fin (4 * k), col (σ v) = col v + 1)

/-- Glue a 4-tuple of color-to-next-color bijections into a single `col`-advancing permutation. -/
private def glueBijs {k : ℕ} (col : Fin (4 * k) → ZMod 4)
    (π : ∀ c : ZMod 4, {x // x ∈ colorClass col c} ≃ {y // y ∈ colorClass col (c + 1)}) :
    Equiv.Perm (Fin (4 * k)) :=
  { toFun := fun v => (π (col v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
    invFun := fun w => ((π (col w - 1)).symm
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ring⟩⟩).1
    left_inv := fun v => by
      dsimp only
      have hv : v ∈ colorClass col (col v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      set y := π (col v) ⟨v, hv⟩
      have hcy : col y.1 = col v + 1 := (Finset.mem_filter.mp y.2).2
      have hsub : col y.1 - 1 = col v := by rw [hcy]; ring
      have heq_sub : ∀ (c₁ c₂ : ZMod 4) (hc : c₁ = c₂) (z : {w // w ∈ colorClass col (c₁ + 1)})
          (hz : z.1 ∈ colorClass col (c₂ + 1)),
          ((π c₁).symm z).1 = ((π c₂).symm ⟨z.1, hz⟩).1 := by
        rintro c₁ _ rfl z _; rfl
      rw [heq_sub (col y.1 - 1) (col v) hsub _ y.2]
      exact congrArg Subtype.val (Equiv.symm_apply_apply (π (col v)) ⟨v, hv⟩)
    right_inv := fun w => by
      dsimp only
      have hw : w ∈ colorClass col (col w - 1 + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ring⟩
      set u := (π (col w - 1)).symm ⟨w, hw⟩
      have hcu : col u.1 = col w - 1 := (Finset.mem_filter.mp u.2).2
      have heq_sub : ∀ (c₁ c₂ : ZMod 4) (hc : c₁ = c₂) (z : {x // x ∈ colorClass col c₁})
          (hz : z.1 ∈ colorClass col c₂),
          (π c₁ z).1 = (π c₂ ⟨z.1, hz⟩).1 := by
        rintro c₁ _ rfl z _; rfl
      rw [heq_sub (col u.1) (col w - 1) hcu _ u.2]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (π (col w - 1)) ⟨w, hw⟩) }

private lemma glueBijs_apply_eq {k : ℕ} (col : Fin (4 * k) → ZMod 4)
    (π : ∀ c : ZMod 4, {x // x ∈ colorClass col c} ≃ {y // y ∈ colorClass col (c + 1)})
    (c : ZMod 4) (x : {v // v ∈ colorClass col c}) :
    glueBijs col π x.1 = (π c x).1 := by
  dsimp only [glueBijs]
  have hcx : col x.1 = c := (Finset.mem_filter.mp x.2).2
  have heq_sub : ∀ (c₁ c₂ : ZMod 4) (hc : c₁ = c₂) (z : {v // v ∈ colorClass col c₁})
      (hz : z.1 ∈ colorClass col c₂),
      (π c₁ z).1 = (π c₂ ⟨z.1, hz⟩).1 := by
    rintro c₁ _ rfl z _; rfl
  exact heq_sub (col x.1) c hcx _ x.2

/-- **Master Block-Determinant Expansion:**
For any coloring `col` and any 4 matrices `M : ZMod 4 → Matrix (Fin (4*k)) (Fin (4*k)) (ZMod 2)`,
the product of the 4 cyclic block determinants equals the sum over all `col`-advancing
permutations `σ ∈ compatPerms col` of `∏ v, M (col v) v (σ v)`. -/
theorem prod_blockDet_eq_sum_compatPerm {k : ℕ} (col : Fin (4 * k) → ZMod 4)
    (M : ZMod 4 → Matrix (Fin (4 * k)) (Fin (4 * k)) (ZMod 2)) :
    (∏ c : ZMod 4, blockDet (M c) (colorClass col c) (colorClass col (c + 1))) =
      ∑ σ ∈ compatPerms col, ∏ v : Fin (4 * k), M (col v) v (σ v) := by
  unfold blockDet
  rw [Fintype.prod_sum]
  refine Finset.sum_bij'
    (fun π _ => glueBijs col π)
    (fun σ hσ c =>
      let hcomp := (Finset.mem_filter.mp hσ).2
      { toFun := fun x => ⟨σ x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hcomp x.1, (Finset.mem_filter.mp x.2).2]⟩⟩
        invFun := fun y => ⟨σ.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 := hcomp (σ.symm y.1)
          rw [Equiv.apply_symm_apply] at h1
          have h2 : col y.1 = c + 1 := (Finset.mem_filter.mp y.2).2
          rw [h2] at h1
          linear_combination -h1⟩⟩
        left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
        right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) })
    (fun π _ => by
      simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      exact (Finset.mem_filter.mp (π (col v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2)
    (fun _ _ => Finset.mem_univ _)
    (fun π _ => by
      funext c; ext x
      exact congrArg Fin.val (glueBijs_apply_eq col π c x))
    (fun σ hσ => by ext v; rfl)
    (fun π _ => by
      have hpart : (Finset.univ : Finset (Fin (4 * k))) =
          (Finset.univ : Finset (ZMod 4)).biUnion (fun c => colorClass col c) := by
        ext v; simp [colorClass]
      conv_rhs => rw [hpart]
      rw [Finset.prod_biUnion]
      · refine Finset.prod_congr rfl (fun c _ => ?_)
        rw [← Finset.prod_attach (colorClass col c)]
        refine Finset.prod_congr rfl (fun x _ => ?_)
        have hcx : col x.1 = c := (Finset.mem_filter.mp x.2).2
        rw [hcx, glueBijs_apply_eq col π c x]
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

/-! ### 2. Link 1: `D₄`-Orbit Decomposition (`F_k(T) = T_even(T) + T_4(T)`) -/

/-- Sum of even-parity orientations (`T₁ + T₂ + T₃`) over canonical 4-partitions. -/
def T_even {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) : ZMod 2 :=
  ∑ col ∈ can4Part hk, ∑ b ∈ evenOri, prod4Det T col b

/-- Standard `T₄` orientation: `B₀ → B₁ → B₂ → B₃` and `B₀ → B₃` (`b = (true, true, true, false)`). -/
def oriT4 : ZMod 4 → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => false

/-- Sum of the canonical transitive 4-cycle orientation over ALL ordered 4-partitions. -/
def T_4 {k : ℕ} (T : Tournament (Fin (4 * k))) : ZMod 2 :=
  ∑ col ∈ ord4Part k, prod4Det T col oriT4

/-- Elements of `D₄` acting on `ZMod 4`: `(s, shift)` sends `c ↦ (if s then -c else c) + shift`. -/
def d4Act (d : Bool × ZMod 4) (c : ZMod 4) : ZMod 4 :=
  (if d.1 then -c else c) + d.2

def d4Inv (d : Bool × ZMod 4) : Bool × ZMod 4 :=
  (d.1, if d.1 then d.2 else -d.2)

lemma d4Act_inv (d : Bool × ZMod 4) (c : ZMod 4) : d4Act (d4Inv d) (d4Act d c) = c := by
  rcases d with ⟨s, sh⟩; cases s <;> simp [d4Act, d4Inv]

lemma d4Act_inv' (d : Bool × ZMod 4) (c : ZMod 4) : d4Act d (d4Act (d4Inv d) c) = c := by
  rcases d with ⟨s, sh⟩; cases s <;> simp [d4Act, d4Inv]

/-- Action of `D₄` on edge orientations `b : ZMod 4 → Bool`. -/
def d4Ori (d : Bool × ZMod 4) (b : ZMod 4 → Bool) : ZMod 4 → Bool :=
  fun c => if d.1 then !(b (d.2 - c - 1)) else b (c - d.2)

lemma prod4Det_d4Act {k : ℕ} (T : Tournament (Fin (4 * k)))
    (col : Fin (4 * k) → ZMod 4) (d : Bool × ZMod 4) (b : ZMod 4 → Bool) :
    prod4Det T (fun v => d4Act d (col v)) (d4Ori d b) = prod4Det T col b := by
  unfold prod4Det
  rcases d with ⟨s, sh⟩
  cases s
  · let e : ZMod 4 ≃ ZMod 4 := Equiv.addRight sh
    refine Fintype.prod_equiv e.symm _ _ (fun c => ?_)
    have he : e.symm c = c - sh := by simp [e, sub_eq_add_neg]
    have h1 : colorClass (fun v => d4Act (false, sh) (col v)) c = colorClass col (c - sh) := by
      ext v; simp only [colorClass, d4Act, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have h2 : colorClass (fun v => d4Act (false, sh) (col v)) (c + 1) = colorClass col (c - sh + 1) := by
      ext v; simp only [colorClass, d4Act, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have h3 : d4Ori (false, sh) b c = b (c - sh) := rfl
    rw [he, h1, h2, h3]
  · let e : ZMod 4 ≃ ZMod 4 :=
      { toFun := fun c => sh - c - 1
        invFun := fun c => sh - c - 1
        left_inv := fun c => by ring
        right_inv := fun c => by ring }
    refine Fintype.prod_equiv e _ _ (fun c => ?_)
    have h1 : colorClass (fun v => d4Act (true, sh) (col v)) c = colorClass col (e c + 1) := by
      ext v; simp only [colorClass, d4Act, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      change -col v + sh = c ↔ col v = (sh - c - 1) + 1
      exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
    have h2 : colorClass (fun v => d4Act (true, sh) (col v)) (c + 1) = colorClass col (e c) := by
      ext v; simp only [colorClass, d4Act, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      change -col v + sh = c + 1 ↔ col v = sh - c - 1
      exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
    have h3 : d4Ori (true, sh) b c = !(b (e c)) := rfl
    rw [h1, h2, h3]
    unfold blockDet
    let invBij : ({x // x ∈ colorClass col (e c + 1)} ≃ {y // y ∈ colorClass col (e c)}) ≃
        ({y // y ∈ colorClass col (e c)} ≃ {x // x ∈ colorClass col (e c + 1)}) :=
      { toFun := fun σ => σ.symm
        invFun := fun σ => σ.symm
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv invBij _ _ (fun σ => ?_)
    refine Fintype.prod_equiv σ _ _ (fun x => ?_)
    simp only [invBij, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Matrix.of_apply]
    cases b (e c) <;> rfl

/-- Explicit inverse of `d ↦ d4Ori d oriT4` on `oddOri`. -/
private def oriT4Inv (b : ZMod 4 → Bool) : Bool × ZMod 4 :=
  match b 0, b 1, b 2, b 3 with
  | true, true, true, false => (false, 0)
  | false, true, true, true => (false, 1)
  | true, false, true, true => (false, 2)
  | true, true, false, true => (false, 3)
  | true, false, false, false => (true, 0)
  | false, true, false, false => (true, 1)
  | false, false, true, false => (true, 2)
  | false, false, false, true => (true, 3)
  | _, _, _, _ => (false, 0)

/-- `d4Ori · oriT4` is a bijection `(Bool × ZMod 4) ≃ oddOri`. -/
private lemma d4Ori_oriT4_bij :
    (∀ d : Bool × ZMod 4, d4Ori d oriT4 ∈ oddOri) ∧
    (∀ d : Bool × ZMod 4, oriT4Inv (d4Ori d oriT4) = d) ∧
    (∀ b ∈ oddOri, d4Ori (oriT4Inv b) oriT4 = b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, sh⟩; cases s <;> fin_cases sh <;> decide
  · rintro ⟨s, sh⟩; cases s <;> fin_cases sh <;> decide
  · intro b hb
    simp only [oddOri, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
      simp [h0, h1, h2, h3] at hb
    all_goals
      funext c
      simp only [oriT4Inv, h0, h1, h2, h3]
      fin_cases c
      · show d4Ori _ oriT4 0 = b 0; rw [h0]; decide
      · show d4Ori _ oriT4 1 = b 1; rw [h1]; decide
      · show d4Ori _ oriT4 2 = b 2; rw [h2]; decide
      · show d4Ori _ oriT4 3 = b 3; rw [h3]; decide

/-- Every `col ∈ ord4Part k` has a UNIQUE `d ∈ Bool × ZMod 4` such that `d4Act d ∘ col ∈ can4Part k`. -/
private lemma exists_unique_d4_to_can {k : ℕ} (hk : 1 ≤ k)
    (col : Fin (4 * k) → ZMod 4) (hcol : col ∈ ord4Part k) :
    ∃! d : Bool × ZMod 4, (fun v => d4Act d (col v)) ∈ can4Part hk := by
  have hcol' : ∀ d : Bool × ZMod 4, (fun v => d4Act d (col v)) ∈ ord4Part k := fun d => by
    rw [mem_ord4Part]; intro c
    have heq : colorClass (fun v => d4Act d (col v)) c = colorClass col (d4Act (d4Inv d) c) := by
      ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [← h, d4Act_inv], fun h => by rw [h, d4Act_inv']⟩
    rw [heq]; exact (mem_ord4Part.mp hcol) _
  let c0 : ZMod 4 := col ⟨0, by omega⟩
  have hne1 : (colorClass col (c0 + 1)).Nonempty := colorClass_nonempty hk hcol _
  have hne3 : (colorClass col (c0 - 1)).Nonempty := colorClass_nonempty hk hcol _
  let m1 := (colorClass col (c0 + 1)).min' hne1
  let m3 := (colorClass col (c0 - 1)).min' hne3
  have hm_ne : m1 ≠ m3 := by
    intro h
    have h1 : col m1 = c0 + 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hne1)).2
    have h3 : col m3 = c0 - 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hne3)).2
    rw [h] at h1
    have hne4 : ∀ x : ZMod 4, x + 1 ≠ x - 1 := by decide
    exact hne4 c0 (h1.symm.trans h3)
  have hclass_false : ∀ c : ZMod 4,
      colorClass (fun v => d4Act (false, -c0) (col v)) c = colorClass col (c + c0) := fun c => by
    ext v; simp only [colorClass, d4Act, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have hclass_true : ∀ c : ZMod 4,
      colorClass (fun v => d4Act (true, c0) (col v)) c = colorClass col (c0 - c) := fun c => by
    ext v; simp only [colorClass, d4Act, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  have hz3_add : (3 : ZMod 4) + c0 = c0 - 1 := by
    have : ∀ x : ZMod 4, (3 : ZMod 4) + x = x - 1 := by decide
    exact this c0
  have hz3_sub : c0 - (3 : ZMod 4) = c0 + 1 := by
    have : ∀ x : ZMod 4, x - (3 : ZMod 4) = x + 1 := by decide
    exact this c0
  have hz1_add : (1 : ZMod 4) + c0 = c0 + 1 := by ring
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · refine ⟨(false, -c0), ?_, ?_⟩
    · simp only [can4Part, Finset.mem_filter]
      refine ⟨hcol' _, by simp [d4Act, c0], ?_⟩
      have h1 : colorClass (fun v => d4Act (false, -c0) (col v)) 1 = colorClass col (c0 + 1) := by
        rw [hclass_false, hz1_add]
      have h3 : colorClass (fun v => d4Act (false, -c0) (col v)) 3 = colorClass col (c0 - 1) := by
        rw [hclass_false, hz3_add]
      refine ⟨h1.symm ▸ hne1, h3.symm ▸ hne3, ?_⟩
      rw [min'_congr h1, min'_congr h3]; exact hlt
    · rintro ⟨s, sh⟩ hd
      simp only [can4Part, Finset.mem_filter] at hd
      rcases hd with ⟨_, h0, ha, hb, hlt'⟩
      cases s
      · have hsh : sh = -c0 := by simp [d4Act] at h0; linear_combination h0
        subst hsh; rfl
      · exfalso
        have hsh : sh = c0 := by simp [d4Act] at h0; linear_combination h0
        subst hsh
        have h1 : colorClass (fun v => d4Act (true, c0) (col v)) 1 = colorClass col (c0 - 1) :=
          hclass_true 1
        have h3 : colorClass (fun v => d4Act (true, c0) (col v)) 3 = colorClass col (c0 + 1) := by
          rw [hclass_true, hz3_sub]
        rw [min'_congr h1, min'_congr h3] at hlt'
        exact lt_asymm hlt hlt'
  · refine ⟨(true, c0), ?_, ?_⟩
    · simp only [can4Part, Finset.mem_filter]
      refine ⟨hcol' _, by simp [d4Act, c0], ?_⟩
      have h1 : colorClass (fun v => d4Act (true, c0) (col v)) 1 = colorClass col (c0 - 1) :=
        hclass_true 1
      have h3 : colorClass (fun v => d4Act (true, c0) (col v)) 3 = colorClass col (c0 + 1) := by
        rw [hclass_true, hz3_sub]
      refine ⟨h1.symm ▸ hne3, h3.symm ▸ hne1, ?_⟩
      rw [min'_congr h1, min'_congr h3]; exact hgt
    · rintro ⟨s, sh⟩ hd
      simp only [can4Part, Finset.mem_filter] at hd
      rcases hd with ⟨_, h0, ha, hb, hlt'⟩
      cases s
      · exfalso
        have hsh : sh = -c0 := by simp [d4Act] at h0; linear_combination h0
        subst hsh
        have h1 : colorClass (fun v => d4Act (false, -c0) (col v)) 1 = colorClass col (c0 + 1) := by
          rw [hclass_false, hz1_add]
        have h3 : colorClass (fun v => d4Act (false, -c0) (col v)) 3 = colorClass col (c0 - 1) := by
          rw [hclass_false, hz3_add]
        rw [min'_congr h1, min'_congr h3] at hlt'
        exact lt_asymm hgt hlt'
      · have hsh : sh = c0 := by simp [d4Act] at h0; linear_combination h0
        subst hsh; rfl

/-- **Link 1 (`D₄`-Orbit Decomposition):**
For every `k ≥ 1` and every `4k`-vertex tournament `T`,
  `((g4Cycles hk T).card : ZMod 2) = T_even hk T + T_4 T`. -/
theorem g4CycleCount_eq_Teven_add_T4 {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) :
    ((g4Cycles hk T).card : ZMod 2) = T_even hk T + T_4 T := by
  rw [g4Cycles_card_zmod2]
  simp_rw [g4Weight_eq_sum_ori]
  have hdisj_ori : Disjoint evenOri oddOri := by
    rw [Finset.disjoint_left]; intro b h1 h2
    simp only [evenOri, oddOri, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hun_ori : evenOri ∪ oddOri = Finset.univ := by
    ext b; simp only [evenOri, oddOri, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases xor (xor (b 0) (b 1)) (xor (b 2) (b 3)) <;> simp
  have hsplit : ∀ col : Fin (4 * k) → ZMod 4,
      (∑ b : ZMod 4 → Bool, prod4Det T col b) =
      (∑ b ∈ evenOri, prod4Det T col b) + (∑ b ∈ oddOri, prod4Det T col b) := fun col => by
    rw [← Finset.sum_union hdisj_ori, hun_ori]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  have hodd : ∀ col, (∑ b ∈ oddOri, prod4Det T col b) =
      ∑ d : Bool × ZMod 4, prod4Det T col (d4Ori d oriT4) := fun col => by
    symm
    refine Finset.sum_bij' (fun d _ => d4Ori d oriT4) (fun b _ => oriT4Inv b)
      (fun d _ => d4Ori_oriT4_bij.1 d)
      (fun _ _ => Finset.mem_univ _)
      (fun d _ => d4Ori_oriT4_bij.2.1 d)
      (fun b hb => d4Ori_oriT4_bij.2.2 b hb)
      (fun _ _ => rfl)
  simp_rw [hodd]
  rw [← Finset.sum_product']
  unfold T_4
  refine Finset.sum_bij
    (fun p _ => fun v => d4Act (d4Inv p.2) (p.1 v))
    (fun p hp => by
      have hcol : p.1 ∈ ord4Part k := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
      rw [mem_ord4Part]; intro c
      have heq : colorClass (fun v => d4Act (d4Inv p.2) (p.1 v)) c = colorClass p.1 (d4Act p.2 c) := by
        ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [← h, d4Act_inv'], fun h => by rw [h, d4Act_inv]⟩
      rw [heq]; exact (mem_ord4Part.mp hcol) _)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hcan1 : p₁.1 ∈ can4Part hk := (Finset.mem_product.mp hp₁).1
      have hcan2 : p₂.1 ∈ can4Part hk := (Finset.mem_product.mp hp₂).1
      set col := fun v => d4Act (d4Inv p₁.2) (p₁.1 v)
      have hcol_ord : col ∈ ord4Part k := by
        have hcol1 : p₁.1 ∈ ord4Part k := (Finset.mem_filter.mp hcan1).1
        rw [mem_ord4Part]; intro c
        have heq1 : colorClass col c = colorClass p₁.1 (d4Act p₁.2 c) := by
          ext v; simp only [colorClass, col, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by rw [← h, d4Act_inv'], fun h => by rw [h, d4Act_inv]⟩
        rw [heq1]; exact (mem_ord4Part.mp hcol1) _
      have h1 : (fun v => d4Act p₁.2 (col v)) = p₁.1 := by funext v; exact d4Act_inv' p₁.2 (p₁.1 v)
      have h2 : (fun v => d4Act p₂.2 (col v)) = p₂.1 := by
        funext v; have hv := congrFun heq v; rw [hv]; exact d4Act_inv' p₂.2 (p₂.1 v)
      rcases exists_unique_d4_to_can hk col hcol_ord with ⟨d₀, _, hd₀⟩
      have hd1 : p₁.2 = d₀ := hd₀ p₁.2 (by dsimp only; rw [h1]; exact hcan1)
      have hd2 : p₂.2 = d₀ := hd₀ p₂.2 (by dsimp only; rw [h2]; exact hcan2)
      have hp2 : p₁.2 = p₂.2 := hd1.trans hd2.symm
      exact Prod.ext (h1.symm.trans (by rw [hp2, h2])) hp2)
    (fun col hcol => by
      rcases exists_unique_d4_to_can hk col hcol with ⟨d, hd, _⟩
      refine ⟨(fun v => d4Act d (col v), d), Finset.mem_product.mpr ⟨hd, Finset.mem_univ d⟩, ?_⟩
      funext v; exact d4Act_inv d (col v))
    (fun p _ => by
      have hinv : (fun v => d4Act p.2 (d4Act (d4Inv p.2) (p.1 v))) = p.1 := by
        funext v; exact d4Act_inv' p.2 (p.1 v)
      have := prod4Det_d4Act T (fun v => d4Act (d4Inv p.2) (p.1 v)) p.2 oriT4
      simpa only [hinv] using this)

/-! ### 3. Link 2: `T_4(T) = hamPathCount T.adj = 1` (via Rédei's Theorem) -/

/-- The `σ`-orbit of vertex `u` inside `Fin n`. -/
def orbitSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.image (fun t : Fin n => (σ ^ t.1) u)

lemma mem_orbitSet_self {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (u : Fin n) :
    u ∈ orbitSet σ u :=
  Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩

lemma pow_mem_orbitSet {n : ℕ} (_hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (u : Fin n) (t : ℕ) :
    (σ ^ t) u ∈ orbitSet σ u := by
  by_cases hlt : t < n
  · exact Finset.mem_image.mpr ⟨⟨t, hlt⟩, Finset.mem_univ _, rfl⟩
  · have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => (σ ^ i.1) u) hcard with
      ⟨i, j, hne, hij⟩
    have hlt_ij : i.1 < j.1 ∨ j.1 < i.1 := by
      have : i.1 ≠ j.1 := fun h => hne (Fin.ext h); omega
    have hper : ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ (σ ^ p) u = u := by
      rcases hlt_ij with h | h
      · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
        have hadd : i.1 + (j.1 - i.1) = j.1 := by omega
        exact (σ ^ i.1).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, hadd, hij])
      · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
        have hadd : j.1 + (i.1 - j.1) = i.1 := by omega
        exact (σ ^ j.1).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, hadd, hij.symm])
    rcases hper with ⟨p, hp_pos, hp_le, hpow_p⟩
    have hq : ∀ q : ℕ, (σ ^ (p * q)) u = u := fun q => by
      induction q with
      | zero => simp
      | succ q ihq => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow_p, ihq]
    have hmod : (σ ^ t) u = (σ ^ (t % p)) u := by
      have hdiv := (Nat.div_add_mod t p).symm
      conv_lhs => rw [hdiv, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hq]
    rw [hmod]
    have hrem : t % p < n := lt_of_lt_of_le (Nat.mod_lt _ hp_pos) hp_le
    exact Finset.mem_image.mpr ⟨⟨t % p, hrem⟩, Finset.mem_univ _, rfl⟩

lemma map_mem_orbitSet {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) {u x : Fin n}
    (hx : x ∈ orbitSet σ u) : σ x ∈ orbitSet σ u := by
  rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
  have h1 : σ ((σ ^ t.1) u) = (σ ^ (t.1 + 1)) u := by rw [pow_succ', Equiv.Perm.mul_apply]
  rw [h1]
  exact pow_mem_orbitSet hn σ u (t.1 + 1)

lemma mem_orbitSet_iff_eq {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    v ∈ orbitSet σ u ↔ orbitSet σ v = orbitSet σ u := by
  have hsub : ∀ a b : Fin n, b ∈ orbitSet σ a → orbitSet σ b ⊆ orbitSet σ a := by
    intro a b hb x hx
    rcases Finset.mem_image.mp hb with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨t2, _, rfl⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    exact pow_mem_orbitSet hn σ a (t2.1 + t1.1)
  have hsymm : ∀ a b : Fin n, b ∈ orbitSet σ a → a ∈ orbitSet σ b := by
    intro a b hb
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    rcases Finset.mem_image.mp hb with ⟨t, _, rfl⟩
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => (σ ^ i.1) a) hcard with
      ⟨i, j, hne, hij⟩
    have hper : ∃ p : ℕ, 0 < p ∧ (σ ^ p) a = a := by
      have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne this with h | h
      · refine ⟨j.1 - i.1, by omega, ?_⟩
        exact (σ ^ i.1).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt h), hij])
      · refine ⟨i.1 - j.1, by omega, ?_⟩
        exact (σ ^ j.1).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt h), hij.symm])
    rcases hper with ⟨p, hp, hpa⟩
    have hmul : ∀ m : ℕ, (σ ^ (p * m)) a = a := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpa, ih]
    have hge : t.1 ≤ p * t.1 := Nat.le_mul_of_pos_left t.1 hp
    have heq : (σ ^ (p * t.1 - t.1)) ((σ ^ t.1) a) = a := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hge, hmul t.1]
    have hmem := pow_mem_orbitSet hn σ ((σ ^ t.1) a) (p * t.1 - t.1)
    rwa [heq] at hmem
  constructor
  · intro hv; exact Finset.Subset.antisymm (hsub u v hv) (hsub v u (hsymm u v hv))
  · intro heq; rw [← heq]; exact mem_orbitSet_self hn σ v

lemma map_mem_orbitSet_iff {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    σ v ∈ orbitSet σ u ↔ v ∈ orbitSet σ u := by
  constructor
  · intro h
    have h1 := (mem_orbitSet_iff_eq hn σ u (σ v)).mp h
    have h2 := map_mem_orbitSet hn σ (mem_orbitSet_self hn σ v)
    rw [mem_orbitSet_iff_eq hn σ v (σ v)] at h2
    rw [← h1, h2]; exact mem_orbitSet_self hn σ v
  · exact map_mem_orbitSet hn σ

/-- If `orbitSet σ d₀ = Finset.univ` on `Fin n` (`n ≥ 1`), then `i ↦ (σ ^ i) d₀` is injective
and `(σ ^ n) d₀ = d₀`. -/
lemma single_orbit_props {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (d₀ : Fin n)
    (horb : ∀ v : Fin n, v ∈ orbitSet σ d₀) :
    Function.Injective (fun i : Fin n => (σ ^ i.1) d₀) ∧ (σ ^ n) d₀ = d₀ := by
  have hcard_orb : (orbitSet σ d₀).card = n := by
    have hun : orbitSet σ d₀ = Finset.univ := by ext x; simp [horb x]
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have hinj : Function.Injective (fun i : Fin n => (σ ^ i.1) d₀) := by
    have hci : (Finset.univ.image (fun i : Fin n => (σ ^ i.1) d₀)).card =
        (Finset.univ : Finset (Fin n)).card := by simpa [orbitSet] using hcard_orb
    intro a b hab
    exact Finset.injOn_of_card_image_eq hci (Finset.mem_univ a) (Finset.mem_univ b) hab
  refine ⟨hinj, ?_⟩
  rcases Finset.mem_image.mp (pow_mem_orbitSet hn σ d₀ n) with ⟨r, _, hr⟩
  by_cases hr0 : r.1 = 0
  · rw [← hr, hr0, pow_zero, Equiv.Perm.one_apply]
  · exfalso
    have hprev : (σ ^ (n - r.1)) d₀ = d₀ := by
      apply (σ ^ r.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt r.2), ← hr]
    have h0 : (⟨n - r.1, by omega⟩ : Fin n) = ⟨0, hn⟩ := hinj (by simpa using hprev)
    have : n - r.1 = 0 := congrArg Fin.val h0
    omega

/-- Build the Hamiltonian path `Equiv.Perm (Fin n)` starting at `σ d₀` and ending at `d₀`
from a single-cycle permutation `σ` on `Fin n`. -/
private noncomputable def permOfSingleOrbit {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (d₀ : Fin n)
    (horb : ∀ v : Fin n, v ∈ orbitSet σ d₀) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => (σ ^ (i.1 + 1)) d₀) (by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have h1 : σ ((σ ^ a.1) d₀) = σ ((σ ^ b.1) d₀) := by
      simpa [pow_succ', Equiv.Perm.mul_apply] using hab
    exact (single_orbit_props hn σ d₀ horb).1 (σ.injective h1))

/-- Applying any color-bijection `f : ZMod 4 ≃ ZMod 4` solely on an orbit `K = orbitSet σ u`
preserves balancedness (`∈ ord4Part k`). -/
lemma recolor_orbit_mem_ord4Part {k : ℕ} (hk : 1 ≤ k)
    (col : Fin (4 * k) → ZMod 4) (hcol : col ∈ ord4Part k)
    (σ : Equiv.Perm (Fin (4 * k))) (hcomp : ∀ v, col (σ v) = col v + 1)
    (u : Fin (4 * k)) (f : ZMod 4 ≃ ZMod 4) :
    (fun v => if v ∈ orbitSet σ u then f (col v) else col v) ∈ ord4Part k := by
  set K := orbitSet σ u
  have hσK : ∀ v, σ v ∈ K ↔ v ∈ K := map_mem_orbitSet_iff (by omega) σ u
  have hstep : ∀ c : ZMod 4, (K.filter (fun v => col v = c)).card = (K.filter (fun v => col v = c + 1)).card :=
    fun c => by
      refine Finset.card_bij (fun v _ => σ v)
        (fun v hv => by
          simp only [Finset.mem_filter] at hv ⊢
          exact ⟨(hσK v).mpr hv.1, by rw [hcomp v, hv.2]⟩)
        (fun v₁ _ v₂ _ h => σ.injective h)
        (fun w hw => by
          simp only [Finset.mem_filter] at hw
          refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨(hσK (σ.symm w)).mp (by simpa using hw.1), ?_⟩,
            Equiv.apply_symm_apply σ w⟩
          have h1 := hcomp (σ.symm w)
          rw [Equiv.apply_symm_apply, hw.2] at h1
          linear_combination -h1)
  have hsame0 : ∀ c : ZMod 4,
      (K.filter (fun v => col v = c)).card = (K.filter (fun v => col v = 0)).card := by
    have h01 : (K.filter (fun v => col v = 0)).card = (K.filter (fun v => col v = 1)).card := by
      simpa using hstep 0
    have h12 : (K.filter (fun v => col v = 1)).card = (K.filter (fun v => col v = 2)).card := by
      have : (1 : ZMod 4) + 1 = 2 := by decide
      simpa [this] using hstep 1
    have h23 : (K.filter (fun v => col v = 2)).card = (K.filter (fun v => col v = 3)).card := by
      have : (2 : ZMod 4) + 1 = 3 := by decide
      simpa [this] using hstep 2
    intro c; fin_cases c
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact ((h01.trans h12).trans h23).symm
  rw [mem_ord4Part]; intro c
  set col' := fun v => if v ∈ K then f (col v) else col v
  have hsplit1 : (colorClass col' c).card =
      (K.filter (fun v => col v = f.symm c)).card + (Kᶜ.filter (fun v => col v = c)).card := by
    have hun : colorClass col' c =
        (K.filter (fun v => col v = f.symm c)) ∪ (Kᶜ.filter (fun v => col v = c)) := by
      ext v; simp only [colorClass, col', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_compl]
      by_cases hv : v ∈ K
      · simp [hv, Equiv.eq_symm_apply]
      · simp [hv]
    have hdisj : Disjoint (K.filter (fun v => col v = f.symm c)) (Kᶜ.filter (fun v => col v = c)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact Finset.mem_compl.mp (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
    rw [hun, Finset.card_union_of_disjoint hdisj]
  have hsplit2 : (colorClass col c).card =
      (K.filter (fun v => col v = c)).card + (Kᶜ.filter (fun v => col v = c)).card := by
    have hun : colorClass col c =
        (K.filter (fun v => col v = c)) ∪ (Kᶜ.filter (fun v => col v = c)) := by
      ext v; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_compl]
      tauto
    have hdisj : Disjoint (K.filter (fun v => col v = c)) (Kᶜ.filter (fun v => col v = c)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact Finset.mem_compl.mp (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
    rw [hun, Finset.card_union_of_disjoint hdisj]
  rw [hsplit1, hsame0 (f.symm c), ← hsame0 c, ← hsplit2]
  exact (mem_ord4Part.mp hcol) c

/-- **Link 2 (`T_4(T) = 1` for ALL `k ≥ 1` and ALL `4k`-tournaments `T`):**
Proved via the 3-case finite involution + `Harborth.Paper2.redei_odd_hamPaths`. -/
theorem T4_eq_one {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) :
    T_4 T = 1 := by
  let Triple := (Fin (4 * k) → ZMod 4) × Equiv.Perm (Fin (4 * k)) × Finset (Fin (4 * k))
  let AllT : Finset Triple :=
    Finset.univ.filter (fun t => t.1 ∈ ord4Part k ∧ t.2.1 ∈ compatPerms t.1 ∧ t.2.2 ⊆ colorClass t.1 3)
  let wt : Triple → ZMod 2 := fun t =>
    ∏ v ∈ (Finset.univ \ t.2.2), T.adj v (t.2.1 v)
  have hT4_exp : T_4 T = ∑ t ∈ AllT, wt t := by
    unfold T_4 prod4Det
    have hinner : ∀ col ∈ ord4Part k,
        (∏ c : ZMod 4, blockDet (Matrix.of (arcDir T (oriT4 c)))
          (colorClass col c) (colorClass col (c + 1))) =
        ∑ σ ∈ compatPerms col, ∑ U ∈ (colorClass col 3).powerset,
          ∏ v ∈ (Finset.univ \ U), T.adj v (σ v) := fun col _ => by
      rw [prod_blockDet_eq_sum_compatPerm col (fun c => Matrix.of (arcDir T (oriT4 c)))]
      refine Finset.sum_congr rfl (fun σ hσ => ?_)
      have hcomp := (Finset.mem_filter.mp hσ).2
      have hsplit : (Finset.univ : Finset (Fin (4 * k))) =
          (colorClass col 3) ∪ (Finset.univ \ colorClass col 3) := by
        ext v; simp [colorClass]
      have hdisj : Disjoint (colorClass col 3) (Finset.univ \ colorClass col 3) :=
        Finset.disjoint_sdiff
      conv_lhs => rw [hsplit]
      rw [Finset.prod_union hdisj]
      have hrest : (∏ v ∈ Finset.univ \ colorClass col 3,
          (Matrix.of (arcDir T (oriT4 (col v)))) v (σ v)) =
          ∏ v ∈ Finset.univ \ colorClass col 3, T.adj v (σ v) := by
        refine Finset.prod_congr rfl (fun v hv => ?_)
        have hne3 : col v ≠ 3 := by simpa [colorClass] using (Finset.mem_sdiff.mp hv).2
        simp only [Matrix.of_apply, arcDir]
        have htrue : oriT4 (col v) = true := by
          generalize col v = c at hne3 ⊢
          fin_cases c
          · rfl
          · rfl
          · rfl
          · exact absurd rfl hne3
        rw [htrue]; rfl
      have hc3 : (∏ v ∈ colorClass col 3,
          (Matrix.of (arcDir T (oriT4 (col v)))) v (σ v)) =
          ∏ v ∈ colorClass col 3, (1 + T.adj v (σ v)) := by
        refine Finset.prod_congr rfl (fun v hv => ?_)
        have h3 : col v = 3 := (Finset.mem_filter.mp hv).2
        have hne : v ≠ σ v := by
          intro heq
          have h1 := hcomp v; rw [← heq] at h1
          have h0 : (1 : ZMod 4) = 0 := by linear_combination -h1
          revert h0; decide
        simp only [Matrix.of_apply, arcDir, h3, oriT4, Bool.false_eq_true, ↓reduceIte]
        have hc := T.complete v (σ v) hne
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        linear_combination hc - T.adj v (σ v) * h2
      rw [hrest, hc3, Finset.prod_add, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun U hU => ?_)
      have hUsub : U ⊆ colorClass col 3 := Finset.mem_powerset.mp hU
      rw [Finset.prod_const_one, one_mul]
      have hdisj2 : Disjoint (colorClass col 3 \ U) (Finset.univ \ colorClass col 3) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      rw [← Finset.prod_union hdisj2]
      congr 1; ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h2⟩ | h2)
        · exact h2
        · intro hvu; exact h2 (hUsub hvu)
      · intro hvu
        by_cases hv3 : v ∈ colorClass col 3
        · exact Or.inl ⟨hv3, hvu⟩
        · exact Or.inr hv3
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun x _ => (x.1.1, x.1.2, x.2))
      (fun t _ => ⟨⟨t.1, t.2.1⟩, t.2.2⟩)
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
        simp only [AllT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx.1.1, hx.1.2, hx.2⟩)
      (fun t ht => by
        simp only [AllT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hT4_exp]
  let hasZeroCut : Triple → Prop := fun t => ∃ u : Fin (4 * k), Disjoint (orbitSet t.2.1 u) t.2.2
  have : DecidablePred hasZeroCut := fun t => by unfold hasZeroCut; infer_instance
  let SA : Finset Triple := AllT.filter hasZeroCut
  let SB : Finset Triple := AllT.filter (fun t => ¬ hasZeroCut t ∧ 2 ≤ t.2.2.card)
  let SC : Finset Triple := AllT.filter (fun t => ¬ hasZeroCut t ∧ t.2.2.card < 2)
  have hpart : AllT = SA ∪ SB ∪ SC := by
    ext t; simp only [SA, SB, SC, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      by_cases h1 : hasZeroCut t
      · exact Or.inl (Or.inl ⟨ht, h1⟩)
      · by_cases h2 : 2 ≤ t.2.2.card
        · exact Or.inl (Or.inr ⟨ht, h1, h2⟩)
        · exact Or.inr ⟨ht, h1, Nat.lt_of_not_ge h2⟩
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
  have hdAB : Disjoint SA SB := by
    rw [Finset.disjoint_left]; intro t h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hdABC : Disjoint (SA ∪ SB) SC := by
    rw [Finset.disjoint_left]; intro t h1 h2
    have hsc := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · exact hsc.1 (Finset.mem_filter.mp ha).2
    · have := (Finset.mem_filter.mp hb).2.2; omega
  rw [hpart, Finset.sum_union hdABC, Finset.sum_union hdAB]
  -- Step 3: `∑ SA = 0` by `+2`-color-shift involution on the min-vertex zero-cut orbit
  have hSA_zero : (∑ t ∈ SA, wt t) = 0 := by
    let minZero (t : Triple) : Fin (4 * k) :=
      if h : (Finset.univ.filter (fun u => Disjoint (orbitSet t.2.1 u) t.2.2)).Nonempty then
        (Finset.univ.filter (fun u => Disjoint (orbitSet t.2.1 u) t.2.2)).min' h
      else ⟨0, by omega⟩
    let ιA : Triple → Triple := fun t =>
      let K := orbitSet t.2.1 (minZero t)
      (fun v => if v ∈ K then t.1 v + 2 else t.1 v, t.2.1, t.2.2)
    have hmin_disj : ∀ t ∈ SA, Disjoint (orbitSet t.2.1 (minZero t)) t.2.2 := fun t ht => by
      have hne : (Finset.univ.filter (fun u => Disjoint (orbitSet t.2.1 u) t.2.2)).Nonempty := by
        rcases (Finset.mem_filter.mp ht).2 with ⟨u, hu⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      simp only [minZero, dif_pos hne]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hmin_eq : ∀ t : Triple, minZero (ιA t) = minZero t := fun _ => rfl
    refine sum_finset_eq_zero_of_fpf_inv SA wt ιA ?_ ?_ ?_ ?_
    · intro t ht
      have htA := (Finset.mem_filter.mp ht).1
      have hAll := (Finset.mem_filter.mp htA).2
      have hdisjK := hmin_disj t ht
      simp only [SA, AllT, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, (Finset.mem_filter.mp ht).2⟩
      · exact recolor_orbit_mem_ord4Part hk t.1 hAll.1 t.2.1 (Finset.mem_filter.mp hAll.2.1).2
          (minZero t) (Equiv.addRight 2)
      · simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and, ιA]
        intro v
        have hcomp := (Finset.mem_filter.mp hAll.2.1).2
        have hσK := map_mem_orbitSet_iff (by omega) t.2.1 (minZero t) v
        by_cases hv : v ∈ orbitSet t.2.1 (minZero t)
        · simp only [hv, hσK.mpr hv, ↓reduceIte, hcomp v]; ring
        · simp only [hv, mt hσK.mp hv, ↓reduceIte, hcomp v]
      · intro v hvU
        have hnotK : v ∉ orbitSet t.2.1 (minZero t) := Finset.disjoint_right.mp hdisjK hvU
        have hv3 : t.1 v = 3 := (Finset.mem_filter.mp (hAll.2.2 hvU)).2
        simp [colorClass, ιA, hnotK, hv3]
    · intro t _
      ext v
      · dsimp only [ιA]; rw [hmin_eq]
        by_cases hv : v ∈ orbitSet t.2.1 (minZero t)
        · simp only [hv, ↓reduceIte]
          have h4 : (2 : ZMod 4) + 2 = 0 := by decide
          rw [add_assoc, h4, add_zero]
        · simp [hv]
      · rfl
      · rfl
    · intro t _ hEq
      have hfun := congrFun (congrArg Prod.fst hEq) (minZero t)
      have hmem : minZero t ∈ orbitSet t.2.1 (minZero t) := mem_orbitSet_self (by omega) t.2.1 _
      simp only [ιA, hmem, ↓reduceIte] at hfun
      have h2 : (2 : ZMod 4) = 0 := by linear_combination hfun
      revert h2; decide
    · intro _ _; rfl
  -- Step 4: `∑ SB = 0` by swapping images of the two smallest elements `d₁ < d₂` of `U`
  have hSB_zero : (∑ t ∈ SB, wt t) = 0 := by
    let swapPair (U : Finset (Fin (4 * k))) : Equiv.Perm (Fin (4 * k)) :=
      if h1 : U.Nonempty then
        let d₁ := U.min' h1
        if h2 : (U.erase d₁).Nonempty then
          Equiv.swap d₁ ((U.erase d₁).min' h2)
        else 1
      else 1
    let ιB : Triple → Triple := fun t => (t.1, t.2.1 * swapPair t.2.2, t.2.2)
    have hsp_props : ∀ U : Finset (Fin (4 * k)), 2 ≤ U.card →
        ∃ d₁ d₂ : Fin (4 * k), d₁ ∈ U ∧ d₂ ∈ U ∧ d₁ ≠ d₂ ∧ swapPair U = Equiv.swap d₁ d₂ := by
      intro U hU
      have h1 : U.Nonempty := Finset.card_pos.mp (by omega)
      let d₁ := U.min' h1
      have h2 : (U.erase d₁).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.min'_mem U h1)]; omega)
      let d₂ := (U.erase d₁).min' h2
      refine ⟨d₁, d₂, Finset.min'_mem U h1,
        Finset.mem_of_mem_erase (Finset.min'_mem _ h2),
        (Finset.ne_of_mem_erase (Finset.min'_mem _ h2)).symm, ?_⟩
      simp [swapPair, h1, h2, d₁, d₂]
    refine sum_finset_eq_zero_of_fpf_inv SB wt ιB ?_ ?_ ?_ ?_
    · intro t ht
      have htB := (Finset.mem_filter.mp ht).2
      have hAll := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      rcases hsp_props t.2.2 htB.2 with ⟨d₁, d₂, hd1U, hd2U, hne, hsp⟩
      simp only [SB, AllT, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hAll.1, ?_, hAll.2.2⟩, ?_, htB.2⟩
      · simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and, ιB, hsp]
        intro v
        have hcomp := (Finset.mem_filter.mp hAll.2.1).2
        have hc1 : t.1 d₁ = 3 := (Finset.mem_filter.mp (hAll.2.2 hd1U)).2
        have hc2 : t.1 d₂ = 3 := (Finset.mem_filter.mp (hAll.2.2 hd2U)).2
        simp only [Equiv.Perm.mul_apply]
        by_cases h1 : v = d₁
        · subst h1; rw [Equiv.swap_apply_left, hcomp d₂, hc1, hc2]
        · by_cases h2 : v = d₂
          · subst h2; rw [Equiv.swap_apply_right, hcomp d₁, hc1, hc2]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hcomp v]
      · intro hzero
        rcases hzero with ⟨u, hu⟩
        apply htB.1
        refine ⟨u, ?_⟩
        have hpow_eq : ∀ m : ℕ, (t.2.1 ^ m) u = ((t.2.1 * swapPair t.2.2) ^ m) u := fun m => by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]
            set x := ((t.2.1 * swapPair t.2.2) ^ m) u
            have hx_orb : x ∈ orbitSet (t.2.1 * swapPair t.2.2) u := pow_mem_orbitSet (by omega) _ u m
            have hx_notU : x ∉ t.2.2 := Finset.disjoint_left.mp hu hx_orb
            have hne1 : x ≠ d₁ := fun h => hx_notU (h ▸ hd1U)
            have hne2 : x ≠ d₂ := fun h => hx_notU (h ▸ hd2U)
            rw [hsp, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have hsub : orbitSet t.2.1 u ⊆ orbitSet (t.2.1 * swapPair t.2.2) u := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
          rw [hpow_eq m.1]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
        exact Disjoint.mono_left hsub hu
    · intro t ht
      rcases hsp_props t.2.2 (Finset.mem_filter.mp ht).2.2 with ⟨d₁, d₂, _, _, _, hsp⟩
      dsimp only [ιB]
      rw [hsp, mul_assoc, Equiv.swap_mul_self, mul_one]
    · intro t ht hEq
      rcases hsp_props t.2.2 (Finset.mem_filter.mp ht).2.2 with ⟨d₁, d₂, _, _, hne, hsp⟩
      have hperm := congrArg (fun x : Triple => x.2.1) hEq
      dsimp only [ιB] at hperm
      rw [hsp] at hperm
      have h1 := congrArg (fun p : Equiv.Perm (Fin (4 * k)) => p d₁) hperm
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
      exact hne (t.2.1.injective h1).symm
    · intro t ht
      rcases hsp_props t.2.2 (Finset.mem_filter.mp ht).2.2 with ⟨d₁, d₂, hd1U, hd2U, _, hsp⟩
      dsimp only [wt, ιB]
      refine Finset.prod_congr rfl (fun v hv => ?_)
      have hvU : v ∉ t.2.2 := (Finset.mem_sdiff.mp hv).2
      have hne1 : v ≠ d₁ := fun h => hvU (h ▸ hd1U)
      have hne2 : v ≠ d₂ := fun h => hvU (h ▸ hd2U)
      rw [hsp, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hSA_zero, hSB_zero, zero_add, zero_add]
  -- Step 5: `∑ SC = hamPathCount T.adj = 1` via exact bijection `SC ≃ Equiv.Perm (Fin (4 * k))`
  have hSC_eq : (∑ t ∈ SC, wt t) = hamPathCount T.adj := by
    unfold hamPathCount
    let cyc : Equiv.Perm (Fin (4 * k)) :=
      { toFun := fun i => ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.1 + (4 * k - 1)) % (4 * k), Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext; dsimp only
          rw [Nat.mod_add_mod]
          have h1 : i.1 + 1 + (4 * k - 1) = i.1 + 4 * k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        right_inv := fun i => by
          ext; dsimp only
          rw [Nat.mod_add_mod]
          have h1 : i.1 + (4 * k - 1) + 1 = i.1 + 4 * k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
    have hcyc_pow : ∀ (m : ℕ) (i : Fin (4 * k)), (cyc ^ m) i = ⟨(i.1 + m) % (4 * k), Nat.mod_lt _ (by omega)⟩ := by
      intro m; induction m with
      | zero => intro i; ext; simp [Nat.mod_eq_of_lt i.2]
      | succ m ih =>
        intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih]; ext
        simp only [cyc, Equiv.coe_fn_mk]
        rw [Nat.mod_add_mod, Nat.add_assoc]
    have hSC_single : ∀ t ∈ SC, ∃ d₀ : Fin (4 * k),
        t.2.2 = {d₀} ∧ ∀ v : Fin (4 * k), v ∈ orbitSet t.2.1 d₀ := fun t ht => by
      have hsc := (Finset.mem_filter.mp ht).2
      have hneU : t.2.2.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hsc.1 ⟨⟨0, by omega⟩, by simp [hemp]⟩
      have hcard1 : t.2.2.card = 1 := by
        have := Finset.card_pos.mpr hneU; omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨d₀, hd₀⟩
      refine ⟨d₀, hd₀, fun v => ?_⟩
      by_contra hnot
      have hdisj : Disjoint (orbitSet t.2.1 v) t.2.2 := by
        rw [hd₀, Finset.disjoint_singleton_right]
        intro hmem
        have := (mem_orbitSet_iff_eq (by omega) t.2.1 v d₀).mp hmem
        exact hnot (this ▸ mem_orbitSet_self (by omega) t.2.1 v)
      exact hsc.1 ⟨v, hdisj⟩
    have hg_mem : ∀ p : Equiv.Perm (Fin (4 * k)),
        ((fun v => ((p.symm v).1 : ZMod 4),
          (p.symm.trans cyc).trans p,
          {p ⟨4 * k - 1, by omega⟩}) : Triple) ∈ SC := fun p => by
      let col : Fin (4 * k) → ZMod 4 := fun v => ((p.symm v).1 : ZMod 4)
      let σ : Equiv.Perm (Fin (4 * k)) := (p.symm.trans cyc).trans p
      let U : Finset (Fin (4 * k)) := {p ⟨4 * k - 1, by omega⟩}
      have hord : col ∈ ord4Part k := by
        rw [mem_ord4Part]; intro c
        have hbij : (colorClass col c).card =
            (Finset.univ.filter (fun i : Fin (4 * k) => (i.1 : ZMod 4) = c)).card := by
          refine Finset.card_bij (fun v _ => p.symm v)
            (fun v hv => by simpa [colorClass, col] using hv)
            (fun _ _ _ _ h => p.symm.injective h)
            (fun i hi => ⟨p i, by simpa [colorClass, col] using hi, Equiv.symm_apply_apply p i⟩)
        rw [hbij]
        have hbij2 : (Finset.univ.filter (fun i : Fin (4 * k) => (i.1 : ZMod 4) = c)).card =
            (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun i _ => ⟨i.1 / 4, by omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h1 i₂ h2 heq => by
              have hc1 : (i₁.1 : ZMod 4) = c := (Finset.mem_filter.mp h1).2
              have hc2 : (i₂.1 : ZMod 4) = c := (Finset.mem_filter.mp h2).2
              have hmod : i₁.1 % 4 = i₂.1 % 4 := by
                have h1m : i₁.1 % 4 = c.val := by
                  have := congrArg ZMod.val hc1; simpa [ZMod.val_natCast] using this
                have h2m : i₂.1 % 4 = c.val := by
                  have := congrArg ZMod.val hc2; simpa [ZMod.val_natCast] using this
                exact h1m.trans h2m.symm
              have hdiv : i₁.1 / 4 = i₂.1 / 4 := congrArg Fin.val heq
              ext; omega)
            (fun j _ => by
              have hlt : 4 * j.1 + c.val < 4 * k := by have := c.val_lt; omega
              refine ⟨⟨4 * j.1 + c.val, hlt⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add, Nat.cast_mul]
                have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
                rw [h4, zero_mul, zero_add, ZMod.natCast_zmod_val]
              · ext; dsimp only; have := c.val_lt; omega)
        rw [hbij2, Finset.card_univ, Fintype.card_fin]
      have hcomp : σ ∈ compatPerms col := by
        simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v
        simp only [col, σ, Equiv.trans_apply, Equiv.symm_apply_apply, cyc, Equiv.coe_fn_mk]
        have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
        by_cases hlt : (p.symm v).1 + 1 < 4 * k
        · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
        · have heq : (p.symm v).1 + 1 = 4 * k := by omega
          rw [heq, Nat.mod_self, Nat.cast_zero]
          have hcast : (((p.symm v).1 + 1 : ℕ) : ZMod 4) = ((4 * k : ℕ) : ZMod 4) := by rw [heq]
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, h4, zero_mul] at hcast
          exact hcast.symm
      have hUsub : U ⊆ colorClass col 3 := by
        intro v hv
        rw [Finset.mem_singleton] at hv; subst hv
        simp only [colorClass, col, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        have h1 : ((4 * k - 1 : ℕ) : ZMod 4) + 1 = 0 := by
          have : (4 * k - 1 : ℕ) + 1 = 4 * k := by omega
          have hcast : (((4 * k - 1 : ℕ) + 1 : ℕ) : ZMod 4) = ((4 * k : ℕ) : ZMod 4) := by rw [this]
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hcast
          have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
          rw [h4, zero_mul] at hcast; exact hcast
        have h3 : (3 : ZMod 4) + 1 = 0 := by decide
        linear_combination h1 - h3
      have hpow_σ : ∀ m : ℕ, ∀ v : Fin (4 * k), (σ ^ m) v = p ((cyc ^ m) (p.symm v)) := by
        intro m; induction m with
        | zero => intro v; simp
        | succ m ih =>
          intro v; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
          simp [σ]
      have hnozero : ¬ hasZeroCut (col, σ, U) := by
        rintro ⟨u, hu⟩
        apply Finset.disjoint_left.mp hu _ (Finset.mem_singleton_self _)
        let d : ℕ := (4 * k - 1 + 4 * k - (p.symm u).1) % (4 * k)
        have hdm : d < 4 * k := Nat.mod_lt _ (by omega)
        refine Finset.mem_image.mpr ⟨⟨d, hdm⟩, Finset.mem_univ _, ?_⟩
        rw [hpow_σ, hcyc_pow]
        congr 1; ext; dsimp only [d]
        rw [Nat.add_mod_mod]
        have hsum : (p.symm u).1 + (4 * k - 1 + 4 * k - (p.symm u).1) = (4 * k - 1) + 4 * k := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [SC, AllT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hord, hcomp, hUsub⟩, hnozero, by simp⟩
    refine Finset.sum_bij'
      (fun t ht => permOfSingleOrbit (by omega) t.2.1 (hSC_single t ht).choose (hSC_single t ht).choose_spec.2)
      (fun p _ =>
        (fun v => ((p.symm v).1 : ZMod 4),
         (p.symm.trans cyc).trans p,
         {p ⟨4 * k - 1, by omega⟩}))
      (fun _ _ => Finset.mem_univ _)
      (fun p _ => hg_mem p)
      (fun t ht => by
        set d₀ := (hSC_single t ht).choose
        have hd₀ : t.2.2 = {d₀} := (hSC_single t ht).choose_spec.1
        have horb : ∀ v : Fin (4 * k), v ∈ orbitSet t.2.1 d₀ := (hSC_single t ht).choose_spec.2
        set p := permOfSingleOrbit (by omega) t.2.1 d₀ horb
        have hp_apply : ∀ i : Fin (4 * k), p i = (t.2.1 ^ (i.1 + 1)) d₀ := fun _ => rfl
        have hpow4k : (t.2.1 ^ (4 * k)) d₀ = d₀ := (single_orbit_props (by omega) t.2.1 d₀ horb).2
        have hp_last : p ⟨4 * k - 1, by omega⟩ = d₀ := by
          rw [hp_apply]; dsimp only
          have h4k : 4 * k - 1 + 1 = 4 * k := by omega
          rw [h4k, hpow4k]
        have hcomp := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.1).2
        have hd0_col : t.1 d₀ = 3 := by
          have hsub := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.2
          have : d₀ ∈ colorClass t.1 3 := hsub (hd₀ ▸ Finset.mem_singleton_self d₀)
          exact (Finset.mem_filter.mp this).2
        have hcol_pow : ∀ m : ℕ, t.1 ((t.2.1 ^ m) d₀) = 3 + (m : ZMod 4) := fun m => by
          induction m with
          | zero => simp [hd0_col]
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hcomp, ih, Nat.cast_succ]; ring
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext v
          have hv : p (p.symm v) = v := Equiv.apply_symm_apply p v
          change ((p.symm v).1 : ZMod 4) = t.1 v
          conv_rhs => rw [← hv]
          rw [hp_apply, hcol_pow, Nat.cast_add, Nat.cast_one]
          have h31 : (3 : ZMod 4) + 1 = 0 := by decide
          linear_combination -h31
        · apply Equiv.ext; intro v
          have hv : p (p.symm v) = v := Equiv.apply_symm_apply p v
          show p (cyc (p.symm v)) = t.2.1 v
          conv_rhs => rw [← hv]
          rw [hp_apply, hp_apply]
          simp only [cyc, Equiv.coe_fn_mk]
          by_cases hlt : (p.symm v).1 + 1 < 4 * k
          · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
          · have heq : (p.symm v).1 + 1 = 4 * k := by omega
            rw [heq, Nat.mod_self, zero_add, pow_one, hpow4k]
        · change ({p ⟨4 * k - 1, by omega⟩} : Finset (Fin (4 * k))) = t.2.2
          rw [hp_last, ← hd₀])
      (fun p _ => by
        let t0 : Triple :=
          (fun v => ((p.symm v).1 : ZMod 4), (p.symm.trans cyc).trans p, {p ⟨4 * k - 1, by omega⟩})
        have hpow_σ : ∀ m : ℕ, ∀ v : Fin (4 * k), (t0.2.1 ^ m) v = p ((cyc ^ m) (p.symm v)) := by
          intro m; induction m with
          | zero => intro v; simp
          | succ m ih =>
            intro v; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            simp [t0]
        apply Equiv.ext; intro i
        unfold permOfSingleOrbit
        rw [Equiv.ofBijective_apply]
        have hd0 : ∀ ht0 : t0 ∈ SC, (hSC_single t0 ht0).choose = p ⟨4 * k - 1, by omega⟩ := fun ht0 =>
          Finset.singleton_inj.mp (hSC_single t0 ht0).choose_spec.1.symm
        rw [hd0 (hg_mem p), hpow_σ, Equiv.symm_apply_apply, hcyc_pow]
        congr 1; ext; dsimp only
        have h4k : 4 * k - 1 + (i.1 + 1) = i.1 + 4 * k := by omega
        rw [h4k, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
      (fun t ht => by
        set d₀ := (hSC_single t ht).choose
        have hd₀ : t.2.2 = {d₀} := (hSC_single t ht).choose_spec.1
        have horb : ∀ v : Fin (4 * k), v ∈ orbitSet t.2.1 d₀ := (hSC_single t ht).choose_spec.2
        set p := permOfSingleOrbit (by omega) t.2.1 d₀ horb
        have hp_apply : ∀ i : Fin (4 * k), p i = (t.2.1 ^ (i.1 + 1)) d₀ := fun _ => rfl
        have hpow4k : (t.2.1 ^ (4 * k)) d₀ = d₀ := (single_orbit_props (by omega) t.2.1 d₀ horb).2
        have hp_last : p ⟨4 * k - 1, by omega⟩ = d₀ := by
          rw [hp_apply]; dsimp only
          have h4k : 4 * k - 1 + 1 = 4 * k := by omega
          rw [h4k, hpow4k]
        dsimp only [wt]
        change (∏ v ∈ Finset.univ \ t.2.2, T.adj v (t.2.1 v)) =
          ∏ j : Fin (4 * k - 1), T.adj (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)
        rw [hd₀]
        refine Finset.prod_bij (fun v hv =>
          ⟨(p.symm v).1, by
            have hne : v ≠ d₀ := by simpa using (Finset.mem_sdiff.mp hv).2
            have hne_i : p.symm v ≠ ⟨4 * k - 1, by omega⟩ := fun h => hne (by
              rw [← Equiv.apply_symm_apply p v, h, hp_last])
            have hne_val : (p.symm v).1 ≠ 4 * k - 1 := fun h => hne_i (Fin.ext h)
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun v₁ _ v₂ _ h =>
            p.symm.injective (Fin.ext (congrArg (fun x : Fin (4 * k - 1) => x.1) h)))
          (fun j _ => by
            refine ⟨p ⟨j.1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
              intro heq
              have h1 : (⟨j.1, by omega⟩ : Fin (4 * k)) = ⟨4 * k - 1, by omega⟩ :=
                p.injective (heq.trans hp_last.symm)
              have : j.1 = 4 * k - 1 := congrArg Fin.val h1
              omega
            · ext; dsimp only; rw [Equiv.symm_apply_apply])
          (fun v hv => by
            dsimp only
            have h1 : p ⟨(p.symm v).1, (p.symm v).2⟩ = v := Equiv.apply_symm_apply p v
            have h2 : p ⟨(p.symm v).1 + 1, by
                have hne : v ≠ d₀ := by simpa using (Finset.mem_sdiff.mp hv).2
                have hne_i : p.symm v ≠ ⟨4 * k - 1, by omega⟩ := fun h => hne (by
                  rw [← Equiv.apply_symm_apply p v, h, hp_last])
                have hne_val : (p.symm v).1 ≠ 4 * k - 1 := fun h => hne_i (Fin.ext h)
                omega⟩ = t.2.1 v := by
              rw [hp_apply]
              change (t.2.1 ^ ((p.symm v).1 + 1 + 1)) d₀ = t.2.1 v
              rw [pow_succ', Equiv.Perm.mul_apply, ← hp_apply (p.symm v), Equiv.apply_symm_apply]
            exact congrArg₂ T.adj h1.symm h2.symm))
  rw [hSC_eq]
  exact redei_odd_hamPaths T

/-! ### 4. Link 3: `T_even(T) = H_std(T)` (Reduction to Hamiltonian `4k`-Cycles) -/

/-- Canonical undirected Hamiltonian `4k`-cycles: permutations `q` with `q 0 = 0` and
`q 1 < q (4*k - 1)`. -/
def canHamCyc {k : ℕ} (hk : 1 ≤ k) : Finset (Equiv.Perm (Fin (4 * k))) :=
  Finset.univ.filter (fun q =>
    q ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
    q ⟨1, by omega⟩ < q ⟨4 * k - 1, by omega⟩)

/-- Weight of a Hamiltonian cycle `q` under edge-orientation `b : ZMod 4 → Bool`. -/
def hamCycMatch {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k)))
    (q : Equiv.Perm (Fin (4 * k))) (b : ZMod 4 → Bool) : ZMod 2 :=
  ∏ i : Fin (4 * k),
    arcDir T (b (i.1 : ZMod 4)) (q i) (q ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩)

/-- Sum over all canonical undirected Hamiltonian `4k`-cycles of `1[x(q) ∈ W_even]`. -/
def H_std {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) : ZMod 2 :=
  ∑ q ∈ canHamCyc hk, ∑ b ∈ evenOri, hamCycMatch hk T q b

/-- Reversal of a Hamiltonian cycle `q` fixing `q 0`: `(revHam q) i = q ((4*k - i) % 4*k)`. -/
def revPermFin {n : ℕ} (hn : 1 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext; dsimp only
    by_cases h0 : i.1 = 0
    · simp [h0]
    · have hlt : n - i.1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsub : n - (n - i.1) = i.1 := by omega
      rw [hsub, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    ext; dsimp only
    by_cases h0 : i.1 = 0
    · simp [h0]
    · have hlt : n - i.1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsub : n - (n - i.1) = i.1 := by omega
      rw [hsub, Nat.mod_eq_of_lt i.2]

private lemma zmod4_sub_facts :
    (0 - (0 : ZMod 4) - 1 = 3) ∧ (0 - (1 : ZMod 4) - 1 = 2) ∧
    (0 - (2 : ZMod 4) - 1 = 1) ∧ (0 - (3 : ZMod 4) - 1 = 0) ∧
    ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧
    ((2 : ZMod 4) + 2 = 0) ∧ ((3 : ZMod 4) + 2 = 1) ∧
    (-(0 : ZMod 4) = 0) ∧ (-(1 : ZMod 4) = 3) ∧ (-(2 : ZMod 4) = 2) ∧ (-(3 : ZMod 4) = 1) ∧
    ((0 : ZMod 4) - 1 = 3) ∧ ((1 : ZMod 4) - 1 = 0) ∧ ((2 : ZMod 4) - 1 = 1) ∧ ((3 : ZMod 4) - 1 = 2) ∧
    (2 - (0 : ZMod 4) = 2) ∧ (2 - (1 : ZMod 4) = 1) ∧ (2 - (2 : ZMod 4) = 0) ∧ (2 - (3 : ZMod 4) = 3) := by
  decide

/-- Global reflection `b ↦ d4Ori (true, 0) b` is an involution preserving `evenOri`. -/
private lemma d4Ori_refl0_even :
    (∀ b : ZMod 4 → Bool, b ∈ evenOri → d4Ori (true, 0) b ∈ evenOri) ∧
    (∀ b : ZMod 4 → Bool, d4Ori (true, 0) (d4Ori (true, 0) b) = b) := by
  have hz := zmod4_sub_facts
  constructor
  · intro b hb
    simp only [evenOri, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    simp only [d4Ori, ↓reduceIte, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1]
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
      simp [h0, h1, h2, h3] at hb ⊢
  · intro b; funext c
    simp only [d4Ori, ↓reduceIte, Bool.not_not]
    congr 1; ring

/-- Reversing a Hamiltonian cycle preserves `∑ b ∈ evenOri, hamCycMatch hk T q b`. -/
lemma hamCycSum_rev {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k)))
    (q : Equiv.Perm (Fin (4 * k))) :
    (∑ b ∈ evenOri, hamCycMatch hk T (revPermFin (by omega) |>.trans q) b) =
    ∑ b ∈ evenOri, hamCycMatch hk T q b := by
  refine Finset.sum_bij' (fun b _ => d4Ori (true, 0) b) (fun b _ => d4Ori (true, 0) b)
    (fun b hb => d4Ori_refl0_even.1 b hb)
    (fun b hb => d4Ori_refl0_even.1 b hb)
    (fun b _ => d4Ori_refl0_even.2 b)
    (fun b _ => d4Ori_refl0_even.2 b)
    (fun b _ => ?_)
  unfold hamCycMatch
  let idxMap : Equiv.Perm (Fin (4 * k)) :=
    { toFun := fun i => ⟨(4 * k - 1 - i.1) % (4 * k), Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(4 * k - 1 - i.1) % (4 * k), Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; dsimp only
        have hlt : 4 * k - 1 - i.1 < 4 * k := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hsub : 4 * k - 1 - (4 * k - 1 - i.1) = i.1 := by omega
        rw [hsub, Nat.mod_eq_of_lt i.2]
      right_inv := fun i => by
        ext; dsimp only
        have hlt : 4 * k - 1 - i.1 < 4 * k := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hsub : 4 * k - 1 - (4 * k - 1 - i.1) = i.1 := by omega
        rw [hsub, Nat.mod_eq_of_lt i.2] }
  refine Fintype.prod_equiv idxMap _ _ (fun i => ?_)
  have hlt1 : 4 * k - 1 - i.1 < 4 * k := by omega
  have h1 : (revPermFin (by omega) |>.trans q) i =
      q ⟨((idxMap i).1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ := by
    rw [Equiv.trans_apply]; congr 1; ext
    simp only [revPermFin, idxMap, Equiv.coe_fn_mk]
    rw [Nat.mod_eq_of_lt hlt1]
    have : 4 * k - 1 - i.1 + 1 = 4 * k - i.1 := by omega
    rw [this]
  have h2 : (revPermFin (by omega) |>.trans q) ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ =
      q (idxMap i) := by
    rw [Equiv.trans_apply]; congr 1; ext
    simp only [revPermFin, idxMap, Equiv.coe_fn_mk]
    rw [Nat.mod_eq_of_lt hlt1]
    by_cases hlt : i.1 + 1 < 4 * k
    · rw [Nat.mod_eq_of_lt hlt]
      have hsub : 4 * k - (i.1 + 1) = 4 * k - 1 - i.1 := by omega
      rw [hsub, Nat.mod_eq_of_lt hlt1]
    · have hi : i.1 = 4 * k - 1 := by omega
      rw [hi]
      have h4k : 4 * k - 1 + 1 = 4 * k := by omega
      rw [h4k, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.sub_self]
  have hc : ((idxMap i).1 : ZMod 4) = 0 - (i.1 : ZMod 4) - 1 := by
    dsimp only [idxMap, Equiv.coe_fn_mk]
    rw [Nat.mod_eq_of_lt hlt1]
    have hsum : (4 * k - 1 - i.1) + i.1 + 1 = 4 * k := by omega
    have hcast : (((4 * k - 1 - i.1) + i.1 + 1 : ℕ) : ZMod 4) = ((4 * k : ℕ) : ZMod 4) := by rw [hsum]
    have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, h4, zero_mul] at hcast
    linear_combination hcast
  rw [h1, h2]
  have hb : d4Ori (true, 0) b ((idxMap i).1 : ZMod 4) = !(b (i.1 : ZMod 4)) := by
    simp only [d4Ori, ↓reduceIte, hc]
    congr 2; ring
  rw [hb]
  cases b (i.1 : ZMod 4) <;> rfl

/-- Orbit of `σ⁻¹` equals orbit of `σ`. -/
lemma orbitSet_inv {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (u : Fin n) :
    orbitSet σ⁻¹ u = orbitSet σ u := by
  have hcancel : ∀ (τ : Equiv.Perm (Fin n)) (m : ℕ) (x : Fin n), (τ ^ m) ((τ⁻¹ ^ m) x) = x := by
    intro τ m; induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x; rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        show τ (τ⁻¹ ((τ⁻¹ ^ m) x)) = (τ⁻¹ ^ m) x from Equiv.apply_symm_apply τ _, ih]
  have h1 : ∀ (τ : Equiv.Perm (Fin n)) (x : Fin n), orbitSet τ⁻¹ x ⊆ orbitSet τ x := by
    intro τ x y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    have hmem : x ∈ orbitSet τ ((τ⁻¹ ^ t.1) x) := by
      have hp := pow_mem_orbitSet hn τ ((τ⁻¹ ^ t.1) x) t.1
      rwa [hcancel τ t.1 x] at hp
    have hEq := (mem_orbitSet_iff_eq hn τ _ x).mp hmem
    rw [hEq]; exact mem_orbitSet_self hn τ _
  exact Finset.Subset.antisymm (h1 σ u) (by simpa using h1 σ⁻¹ u)

/-- Permutation equal to `σ⁻¹` on `K` (a union of orbits of `σ`) and equal to `σ` outside `K`. -/
private def restrictInv {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (u : Fin n) :
    Equiv.Perm (Fin n) :=
  let K := orbitSet σ u
  have hσK : ∀ v, σ v ∈ K ↔ v ∈ K := map_mem_orbitSet_iff hn σ u
  have hσiK : ∀ v, σ.symm v ∈ K ↔ v ∈ K := fun v => by
    have := hσK (σ.symm v); rw [Equiv.apply_symm_apply] at this; exact this.symm
  { toFun := fun v => if v ∈ K then σ.symm v else σ v
    invFun := fun v => if v ∈ K then σ v else σ.symm v
    left_inv := fun v => by
      dsimp only
      by_cases hv : v ∈ K
      · rw [if_pos hv, if_pos ((hσiK v).mpr hv), Equiv.apply_symm_apply]
      · rw [if_neg hv, if_neg (mt (hσK v).mp hv), Equiv.symm_apply_apply]
    right_inv := fun v => by
      dsimp only
      by_cases hv : v ∈ K
      · rw [if_pos hv, if_pos ((hσK v).mpr hv), Equiv.symm_apply_apply]
      · rw [if_neg hv, if_neg (mt (hσiK v).mp hv), Equiv.apply_symm_apply] }

private lemma restrictInv_orbitSet {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (u w : Fin n) :
    orbitSet (restrictInv hn σ u) w = orbitSet σ w := by
  set K := orbitSet σ u
  by_cases hw : w ∈ K
  · have hpow : ∀ m : ℕ, ((restrictInv hn σ u) ^ m) w = (σ⁻¹ ^ m) w := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        have hmem : (σ⁻¹ ^ m) w ∈ K := by
          have h1 : (σ⁻¹ ^ m) w ∈ orbitSet σ⁻¹ w := pow_mem_orbitSet hn σ⁻¹ w m
          rw [orbitSet_inv hn σ w, (mem_orbitSet_iff_eq hn σ u w).mp hw] at h1
          exact h1
        change (if (σ⁻¹ ^ m) w ∈ K then σ.symm ((σ⁻¹ ^ m) w) else σ ((σ⁻¹ ^ m) w)) = σ⁻¹ ((σ⁻¹ ^ m) w)
        rw [if_pos hmem]; rfl
    have heq : orbitSet (restrictInv hn σ u) w = orbitSet σ⁻¹ w := by
      ext x; simp only [orbitSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨m, (hpow m.1).symm⟩
      · rintro ⟨m, rfl⟩; exact ⟨m, hpow m.1⟩
    rw [heq, orbitSet_inv hn σ w]
  · have hpow : ∀ m : ℕ, ((restrictInv hn σ u) ^ m) w = (σ ^ m) w := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        have hnot : (σ ^ m) w ∉ K := by
          intro hmem
          have h1 := (mem_orbitSet_iff_eq hn σ u ((σ ^ m) w)).mp hmem
          have h2 : (σ ^ m) w ∈ orbitSet σ w := pow_mem_orbitSet hn σ w m
          have h3 := (mem_orbitSet_iff_eq hn σ w ((σ ^ m) w)).mp h2
          have : w ∈ K := by dsimp only [K]; rw [← h1, h3]; exact mem_orbitSet_self hn σ w
          exact hw this
        change (if (σ ^ m) w ∈ K then σ.symm ((σ ^ m) w) else σ ((σ ^ m) w)) = σ ((σ ^ m) w)
        rw [if_neg hnot]
    ext x; simp only [orbitSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨m, (hpow m.1).symm⟩
    · rintro ⟨m, rfl⟩; exact ⟨m, hpow m.1⟩

/-- Helper: build the canonical Hamiltonian cycle permutation `i ↦ (σ ^ i) 0` from a
single-cycle permutation `σ` on `Fin n`. -/
private noncomputable def permOfOrbit0 {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (horb : ∀ v : Fin n, v ∈ orbitSet σ ⟨0, hn⟩) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => (σ ^ i.1) ⟨0, hn⟩)
    (Finite.injective_iff_bijective.mp (single_orbit_props hn σ ⟨0, hn⟩ horb).1)

/-- **Link 3 (`T_even hk T = H_std hk T` for ALL `k ≥ 1` and ALL `4k`-tournaments `T`):**
Every multi-cycle `(col, b, σ)` cancels via the `D₄`-commuting involution, leaving only
single-cycle permutations which biject with `canHamCyc hk`. -/
theorem Teven_eq_Hstd {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) :
    T_even hk T = H_std hk T := by
  let State := (Fin (4 * k) → ZMod 4) × (ZMod 4 → Bool) × Equiv.Perm (Fin (4 * k))
  let AllS : Finset State :=
    Finset.univ.filter (fun s => s.1 ∈ can4Part hk ∧ s.2.1 ∈ evenOri ∧ s.2.2 ∈ compatPerms s.1)
  let wt : State → ZMod 2 := fun s =>
    ∏ v : Fin (4 * k), arcDir T (s.2.1 (s.1 v)) v (s.2.2 v)
  have hTeven_exp : T_even hk T = ∑ s ∈ AllS, wt s := by
    unfold T_even prod4Det
    have hinner : ∀ col ∈ can4Part hk, ∀ b ∈ evenOri,
        (∏ c : ZMod 4, blockDet (Matrix.of (arcDir T (b c)))
          (colorClass col c) (colorClass col (c + 1))) =
        ∑ σ ∈ compatPerms col, ∏ v : Fin (4 * k), arcDir T (b (col v)) v (σ v) := fun col _ b _ =>
      prod_blockDet_eq_sum_compatPerm col (fun c => Matrix.of (arcDir T (b c)))
    calc (∑ col ∈ can4Part hk, ∑ b ∈ evenOri,
            ∏ c : ZMod 4, blockDet (Matrix.of (arcDir T (b c)))
              (colorClass col c) (colorClass col (c + 1)))
        = ∑ col ∈ can4Part hk, ∑ b ∈ evenOri, ∑ σ ∈ compatPerms col,
            ∏ v : Fin (4 * k), arcDir T (b (col v)) v (σ v) := by
              refine Finset.sum_congr rfl (fun col hcol => Finset.sum_congr rfl (fun b hb => hinner col hcol b hb))
      _ = ∑ s ∈ AllS, wt s := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij'
              (fun x _ => (x.1.1, x.1.2, x.2))
              (fun s _ => ⟨⟨s.1, s.2.1⟩, s.2.2⟩)
              (fun x hx => by
                simp only [Finset.mem_sigma] at hx
                simp only [AllS, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hx.1.1, hx.1.2, hx.2⟩)
              (fun s hs => by
                simp only [AllS, Finset.mem_filter, Finset.mem_univ, true_and] at hs
                simp only [Finset.mem_sigma]
                exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hTeven_exp]
  let SMulti : Finset State := AllS.filter (fun s => orbitSet s.2.2 ⟨0, by omega⟩ ≠ Finset.univ)
  let SSingle : Finset State := AllS.filter (fun s => orbitSet s.2.2 ⟨0, by omega⟩ = Finset.univ)
  have hpart : AllS = SMulti ∪ SSingle := by
    ext s; simp only [SMulti, SSingle, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint SMulti SSingle := by
    rw [Finset.disjoint_left]; intro s h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.sum_union hdisj]
  -- Part A: `∑ SMulti = 0` via the `D₄`-commuting multi-cycle involution!
  have hMulti_zero : (∑ s ∈ SMulti, wt s) = 0 := by
    -- Minimum vertex outside `orbitSet σ 0`
    let minOut (σ : Equiv.Perm (Fin (4 * k))) : Fin (4 * k) :=
      if h : (Finset.univ.filter (fun u => u ∉ orbitSet σ ⟨0, by omega⟩)).Nonempty then
        (Finset.univ.filter (fun u => u ∉ orbitSet σ ⟨0, by omega⟩)).min' h
      else ⟨0, by omega⟩
    have hminOut_not : ∀ σ : Equiv.Perm (Fin (4 * k)),
        orbitSet σ ⟨0, by omega⟩ ≠ Finset.univ →
        minOut σ ∉ orbitSet σ ⟨0, by omega⟩ := fun σ hne => by
      have hex : (Finset.univ.filter (fun u => u ∉ orbitSet σ ⟨0, by omega⟩)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne; ext u; simp only [Finset.mem_univ, iff_true]
        by_contra hnu
        have : u ∈ Finset.univ.filter (fun u => u ∉ orbitSet σ ⟨0, by omega⟩) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnu⟩
        rw [hemp] at this; exact Finset.notMem_empty u this
      simp only [minOut, dif_pos hex]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2
    -- Local involution `ι₀` acting solely on `K = orbitSet σ (minOut σ)` (disjoint from `orbitSet σ 0`)
    let ι₀ : State → State := fun s =>
      let K := orbitSet s.2.2 (minOut s.2.2)
      if s.2.1 0 = s.2.1 2 then
        (fun v => if v ∈ K then s.1 v + 2 else s.1 v, s.2.1, s.2.2)
      else if s.2.1 0 = s.2.1 1 then
        (fun v => if v ∈ K then -s.1 v else s.1 v, s.2.1, restrictInv (by omega) s.2.2 (minOut s.2.2))
      else
        (fun v => if v ∈ K then 2 - s.1 v else s.1 v, s.2.1, restrictInv (by omega) s.2.2 (minOut s.2.2))
    -- Global reflection `r`: `col ↦ -col`, `b ↦ d4Ori (true, 0) b`, `σ ↦ σ⁻¹`
    let refl : State → State := fun s =>
      (fun v => -s.1 v, d4Ori (true, 0) s.2.1, s.2.2⁻¹)
    -- Projected involution onto `can4Part hk`:
    let ι : State → State := fun s =>
      if (ι₀ s).1 ∈ can4Part hk then ι₀ s else refl (ι₀ s)
    -- Helper: `refl` preserves orbits, `minOut`, `ord4Part`, `evenOri`, `compatPerms`, `wt`, and `col 0 = 0`,
    -- and FLIPS membership in `can4Part hk`!
    have hrefl_orb : ∀ (σ : Equiv.Perm (Fin (4 * k))) (u : Fin (4 * k)),
        orbitSet σ⁻¹ u = orbitSet σ u := fun σ u => orbitSet_inv (by omega) σ u
    have hrefl_minOut : ∀ σ : Equiv.Perm (Fin (4 * k)), minOut σ⁻¹ = minOut σ := fun σ => by
      simp only [minOut, hrefl_orb]
    have hι0_orb : ∀ s : State, ∀ u : Fin (4 * k),
        orbitSet (ι₀ s).2.2 u = orbitSet s.2.2 u := fun s u => by
      dsimp only [ι₀]
      split_ifs
      · rfl
      · exact restrictInv_orbitSet (by omega) s.2.2 (minOut s.2.2) u
      · exact restrictInv_orbitSet (by omega) s.2.2 (minOut s.2.2) u
    have hι0_minOut : ∀ s : State, minOut (ι₀ s).2.2 = minOut s.2.2 := fun s => by
      simp only [minOut, hι0_orb]
    -- Helper: `refl` preserves the 3 branches of `ι₀` (`b 0 = b 2`, `b 0 = b 1`, else)!
    have hrefl_branch1 : ∀ b ∈ evenOri,
        (d4Ori (true, 0) b 0 = d4Ori (true, 0) b 2 ↔ b 0 = b 2) := by
      have hz := zmod4_sub_facts
      intro b hb
      simp only [evenOri, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [d4Ori, ↓reduceIte, hz.1, hz.2.2.1]
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
        simp [h0, h1, h2, h3] at hb ⊢
    have hrefl_branch2 : ∀ b ∈ evenOri,
        (d4Ori (true, 0) b 0 = d4Ori (true, 0) b 1 ↔ b 0 = b 1) := by
      have hz := zmod4_sub_facts
      intro b hb
      simp only [evenOri, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [d4Ori, ↓reduceIte, hz.1, hz.2.1]
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
        simp [h0, h1, h2, h3] at hb ⊢
    have hι0_comm_refl : ∀ s : State, s.2.1 ∈ evenOri → ι₀ (refl s) = refl (ι₀ s) := fun s hb => by
      have hbr1 := hrefl_branch1 s.2.1 hb
      have hbr2 := hrefl_branch2 s.2.1 hb
      dsimp only [ι₀, refl]
      simp only [hrefl_minOut, hrefl_orb]
      by_cases h1 : s.2.1 0 = s.2.1 2
      · rw [if_pos (hbr1.mpr h1), if_pos h1]
        refine Prod.ext ?_ (Prod.ext rfl rfl)
        funext v; dsimp only; split_ifs with hv
        · have hneg2 : (-(2 : ZMod 4)) = 2 := by decide
          linear_combination -hneg2
        · rfl
      · rw [if_neg (mt hbr1.mp h1), if_neg h1]
        by_cases h2 : s.2.1 0 = s.2.1 1
        · rw [if_pos (hbr2.mpr h2), if_pos h2]
          refine Prod.ext ?_ (Prod.ext rfl ?_)
          · funext v; dsimp only; split_ifs <;> ring
          · apply Equiv.ext; intro v
            change (if v ∈ orbitSet s.2.2⁻¹ (minOut s.2.2) then s.2.2 v else s.2.2⁻¹ v) =
              (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2 v else s.2.2.symm v)
            rw [hrefl_orb]; split_ifs <;> rfl
        · rw [if_neg (mt hbr2.mp h2), if_neg h2]
          refine Prod.ext ?_ (Prod.ext rfl ?_)
          · funext v; dsimp only; split_ifs with hv
            · have hneg2 : (-(2 : ZMod 4)) = 2 := by decide
              linear_combination -hneg2
            · rfl
          · apply Equiv.ext; intro v
            change (if v ∈ orbitSet s.2.2⁻¹ (minOut s.2.2) then s.2.2 v else s.2.2⁻¹ v) =
              (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2 v else s.2.2.symm v)
            rw [hrefl_orb]; split_ifs <;> rfl
    have hrefl_invol : ∀ s : State, refl (refl s) = s := fun s => by
      refine Prod.ext (by funext v; simp [refl]) (Prod.ext (d4Ori_refl0_even.2 s.2.1) (by simp [refl]))
    have hι0_invol : ∀ s : State, ι₀ (ι₀ s) = s := fun s => by
      have hmoR : minOut (restrictInv (by omega) s.2.2 (minOut s.2.2)) = minOut s.2.2 := by
        simp only [minOut, restrictInv_orbitSet]
      have horbR : orbitSet (restrictInv (by omega) s.2.2 (minOut s.2.2)) (minOut s.2.2) =
          orbitSet s.2.2 (minOut s.2.2) := restrictInv_orbitSet (by omega) s.2.2 _ _
      dsimp only [ι₀]
      split_ifs with h1 h2
      · refine Prod.ext ?_ (Prod.ext rfl rfl)
        funext v; dsimp only; split_ifs with hv
        · have h22 : (2 : ZMod 4) + 2 = 0 := by decide
          rw [add_assoc, h22, add_zero]
        · rfl
      · refine Prod.ext ?_ (Prod.ext rfl ?_)
        · funext v; dsimp only; rw [hmoR, horbR]; split_ifs <;> ring
        · apply Equiv.ext; intro v
          show (if v ∈ orbitSet (restrictInv (by omega) s.2.2 (minOut s.2.2))
                (minOut (restrictInv (by omega) s.2.2 (minOut s.2.2)))
              then (restrictInv (by omega) s.2.2 (minOut s.2.2)).symm v
              else (restrictInv (by omega) s.2.2 (minOut s.2.2)) v) = s.2.2 v
          rw [hmoR, horbR]
          by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
          · rw [if_pos hv]; change (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2 v else s.2.2.symm v) = s.2.2 v; rw [if_pos hv]
          · rw [if_neg hv]; change (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2.symm v else s.2.2 v) = s.2.2 v; rw [if_neg hv]
      · refine Prod.ext ?_ (Prod.ext rfl ?_)
        · funext v; dsimp only; rw [hmoR, horbR]; split_ifs <;> ring
        · apply Equiv.ext; intro v
          show (if v ∈ orbitSet (restrictInv (by omega) s.2.2 (minOut s.2.2))
                (minOut (restrictInv (by omega) s.2.2 (minOut s.2.2)))
              then (restrictInv (by omega) s.2.2 (minOut s.2.2)).symm v
              else (restrictInv (by omega) s.2.2 (minOut s.2.2)) v) = s.2.2 v
          rw [hmoR, horbR]
          by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
          · rw [if_pos hv]; change (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2 v else s.2.2.symm v) = s.2.2 v; rw [if_pos hv]
          · rw [if_neg hv]; change (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2.symm v else s.2.2 v) = s.2.2 v; rw [if_neg hv]
    -- Helper: `ι₀` preserves `ord4Part`, `col 0 = 0`, `evenOri`, `compatPerms`, `wt`, and `SMulti`'s orbit condition
    have hι0_valid : ∀ s ∈ SMulti,
        (ι₀ s).1 ∈ ord4Part k ∧ (ι₀ s).1 ⟨0, by omega⟩ = 0 ∧
        (ι₀ s).2.1 ∈ evenOri ∧ (ι₀ s).2.2 ∈ compatPerms (ι₀ s).1 ∧
        wt (ι₀ s) = wt s := fun s hs => by
      have hsAll := (Finset.mem_filter.mp hs).1
      have hneU := (Finset.mem_filter.mp hs).2
      have hcan := (Finset.mem_filter.mp hsAll).2.1
      have hord := (Finset.mem_filter.mp hcan).1
      have h0 := (Finset.mem_filter.mp hcan).2.1
      have hev := (Finset.mem_filter.mp hsAll).2.2.1
      have hcomp := (Finset.mem_filter.mp (Finset.mem_filter.mp hsAll).2.2.2).2
      have h0_notK : (⟨0, by omega⟩ : Fin (4 * k)) ∉ orbitSet s.2.2 (minOut s.2.2) := by
        intro hmem
        have h1 := (mem_orbitSet_iff_eq (by omega) s.2.2 (minOut s.2.2) ⟨0, by omega⟩).mp hmem
        have h2 : minOut s.2.2 ∈ orbitSet s.2.2 ⟨0, by omega⟩ := by
          rw [h1]; exact mem_orbitSet_self (by omega) s.2.2 _
        exact hminOut_not s.2.2 hneU h2
      have hσK : ∀ v, s.2.2 v ∈ orbitSet s.2.2 (minOut s.2.2) ↔ v ∈ orbitSet s.2.2 (minOut s.2.2) :=
        map_mem_orbitSet_iff (by omega) s.2.2 (minOut s.2.2)
      have hσiK : ∀ v, s.2.2.symm v ∈ orbitSet s.2.2 (minOut s.2.2) ↔ v ∈ orbitSet s.2.2 (minOut s.2.2) :=
        fun v => by have := hσK (s.2.2.symm v); rw [Equiv.apply_symm_apply] at this; exact this.symm
      have hcomp_symm : ∀ v, s.1 (s.2.2.symm v) = s.1 v - 1 := fun v => by
        have h1 := hcomp (s.2.2.symm v); rw [Equiv.apply_symm_apply] at h1; linear_combination -h1
      have hz := zmod4_sub_facts
      dsimp only [ι₀]
      split_ifs with hb1 hb2
      · refine ⟨recolor_orbit_mem_ord4Part hk s.1 hord s.2.2 hcomp (minOut s.2.2) (Equiv.addRight 2),
          by simp [h0_notK, h0], hev, ?_, ?_⟩
        · simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and]
          intro v; by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
          · simp only [hv, (hσK v).mpr hv, ↓reduceIte, hcomp v]; ring
          · simp only [hv, mt (hσK v).mp hv, ↓reduceIte, hcomp v]
        · dsimp only [wt]
          refine Finset.prod_congr rfl (fun v _ => ?_)
          by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
          · simp only [hv, ↓reduceIte]
            have hper : ∀ c : ZMod 4, s.2.1 (c + 2) = s.2.1 c := by
              have hev' : xor (xor (s.2.1 0) (s.2.1 1)) (xor (s.2.1 2) (s.2.1 3)) = false :=
                (Finset.mem_filter.mp hev).2
              intro c; generalize hb0 : s.2.1 0 = b0, hb1' : s.2.1 1 = b1, hb2' : s.2.1 2 = b2, hb3 : s.2.1 3 = b3 at hb1 hev'
              cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hb1 hev'
              all_goals
                fin_cases c
                · show s.2.1 (0 + 2) = s.2.1 0; rw [hz.2.2.2.2.1, hb2', hb0]
                · show s.2.1 (1 + 2) = s.2.1 1; rw [hz.2.2.2.2.2.1, hb3, hb1']
                · show s.2.1 (2 + 2) = s.2.1 2; rw [hz.2.2.2.2.2.2.1, hb0, hb2']
                · show s.2.1 (3 + 2) = s.2.1 3; rw [hz.2.2.2.2.2.2.2.1, hb1', hb3]
            rw [hper (s.1 v)]
          · simp [hv]
      · let fNeg : ZMod 4 ≃ ZMod 4 :=
          { toFun := fun c => -c, invFun := fun c => -c, left_inv := fun c => by ring, right_inv := fun c => by ring }
        refine ⟨recolor_orbit_mem_ord4Part hk s.1 hord s.2.2 hcomp (minOut s.2.2) fNeg,
          by simp [h0_notK, h0], hev, ?_, ?_⟩
        · simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and, restrictInv, Equiv.coe_fn_mk]
          intro v; by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
          · simp only [hv, ↓reduceIte, (hσiK v).mpr hv, hcomp_symm v]; ring
          · simp only [hv, ↓reduceIte, mt (hσK v).mp hv, hcomp v]
        · dsimp only [wt]
          let ψ : Equiv.Perm (Fin (4 * k)) :=
            { toFun := fun v => if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2 v else v
              invFun := fun v => if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2.symm v else v
              left_inv := fun v => by
                dsimp only; by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
                · rw [if_pos hv, if_pos ((hσK v).mpr hv), Equiv.symm_apply_apply]
                · rw [if_neg hv, if_neg hv]
              right_inv := fun v => by
                dsimp only; by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
                · rw [if_pos hv, if_pos ((hσiK v).mpr hv), Equiv.apply_symm_apply]
                · rw [if_neg hv, if_neg hv] }
          refine Fintype.prod_equiv ψ.symm _ _ (fun v => ?_)
          by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
          · have hψ : ψ.symm v = s.2.2.symm v := by simp [ψ, hv]
            change arcDir T (s.2.1 (if v ∈ orbitSet s.2.2 (minOut s.2.2) then -s.1 v else s.1 v)) v
              (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2.symm v else s.2.2 v) =
              arcDir T (s.2.1 (s.1 (ψ.symm v))) (ψ.symm v) (s.2.2 (ψ.symm v))
            rw [if_pos hv, if_pos hv, hψ, Equiv.apply_symm_apply, hcomp_symm v]
            have hb_eq : ∀ c : ZMod 4, s.2.1 (-c) = !(s.2.1 (c - 1)) := by
              have hev' : xor (xor (s.2.1 0) (s.2.1 1)) (xor (s.2.1 2) (s.2.1 3)) = false :=
                (Finset.mem_filter.mp hev).2
              intro c; generalize hb0 : s.2.1 0 = b0, hb1' : s.2.1 1 = b1, hb2' : s.2.1 2 = b2, hb3 : s.2.1 3 = b3 at hb1 hb2 hev'
              cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hb1 hb2 hev'
              all_goals
                fin_cases c
                · show s.2.1 (-0) = !(s.2.1 (0 - 1)); rw [hz.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.1, hb0, hb3]; rfl
                · show s.2.1 (-1) = !(s.2.1 (1 - 1)); rw [hz.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb3, hb0]; rfl
                · show s.2.1 (-2) = !(s.2.1 (2 - 1)); rw [hz.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb2', hb1']; rfl
                · show s.2.1 (-3) = !(s.2.1 (3 - 1)); rw [hz.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb1', hb2']; rfl
            rw [hb_eq (s.1 v)]
            cases s.2.1 (s.1 v - 1) <;> rfl
          · have hψ : ψ.symm v = v := by simp [ψ, hv]
            change arcDir T (s.2.1 (if v ∈ orbitSet s.2.2 (minOut s.2.2) then -s.1 v else s.1 v)) v
              (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2.symm v else s.2.2 v) =
              arcDir T (s.2.1 (s.1 (ψ.symm v))) (ψ.symm v) (s.2.2 (ψ.symm v))
            rw [if_neg hv, if_neg hv, hψ]
      · let fRefl2 : ZMod 4 ≃ ZMod 4 :=
          { toFun := fun c => 2 - c, invFun := fun c => 2 - c, left_inv := fun c => by ring, right_inv := fun c => by ring }
        refine ⟨recolor_orbit_mem_ord4Part hk s.1 hord s.2.2 hcomp (minOut s.2.2) fRefl2,
          by simp [h0_notK, h0], hev, ?_, ?_⟩
        · simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and, restrictInv, Equiv.coe_fn_mk]
          intro v; by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
          · simp only [hv, ↓reduceIte, (hσiK v).mpr hv, hcomp_symm v]; ring
          · simp only [hv, ↓reduceIte, mt (hσK v).mp hv, hcomp v]
        · dsimp only [wt]
          let ψ : Equiv.Perm (Fin (4 * k)) :=
            { toFun := fun v => if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2 v else v
              invFun := fun v => if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2.symm v else v
              left_inv := fun v => by
                dsimp only; by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
                · rw [if_pos hv, if_pos ((hσK v).mpr hv), Equiv.symm_apply_apply]
                · rw [if_neg hv, if_neg hv]
              right_inv := fun v => by
                dsimp only; by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
                · rw [if_pos hv, if_pos ((hσiK v).mpr hv), Equiv.apply_symm_apply]
                · rw [if_neg hv, if_neg hv] }
          refine Fintype.prod_equiv ψ.symm _ _ (fun v => ?_)
          by_cases hv : v ∈ orbitSet s.2.2 (minOut s.2.2)
          · have hψ : ψ.symm v = s.2.2.symm v := by simp [ψ, hv]
            change arcDir T (s.2.1 (if v ∈ orbitSet s.2.2 (minOut s.2.2) then 2 - s.1 v else s.1 v)) v
              (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2.symm v else s.2.2 v) =
              arcDir T (s.2.1 (s.1 (ψ.symm v))) (ψ.symm v) (s.2.2 (ψ.symm v))
            rw [if_pos hv, if_pos hv, hψ, Equiv.apply_symm_apply, hcomp_symm v]
            have hb_eq : ∀ c : ZMod 4, s.2.1 (2 - c) = !(s.2.1 (c - 1)) := by
              have hev' : xor (xor (s.2.1 0) (s.2.1 1)) (xor (s.2.1 2) (s.2.1 3)) = false :=
                (Finset.mem_filter.mp hev).2
              intro c; generalize hb0 : s.2.1 0 = b0, hb1' : s.2.1 1 = b1, hb2' : s.2.1 2 = b2, hb3 : s.2.1 3 = b3 at hb1 hb2 hev'
              cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hb1 hb2 hev'
              all_goals
                fin_cases c
                · show s.2.1 (2 - 0) = !(s.2.1 (0 - 1)); rw [hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.1, hb2', hb3]; rfl
                · show s.2.1 (2 - 1) = !(s.2.1 (1 - 1)); rw [hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb1', hb0]; rfl
                · show s.2.1 (2 - 2) = !(s.2.1 (2 - 1)); rw [hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb0, hb1']; rfl
                · show s.2.1 (2 - 3) = !(s.2.1 (3 - 1)); rw [hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb3, hb2']; rfl
            rw [hb_eq (s.1 v)]
            cases s.2.1 (s.1 v - 1) <;> rfl
          · have hψ : ψ.symm v = v := by simp [ψ, hv]
            change arcDir T (s.2.1 (if v ∈ orbitSet s.2.2 (minOut s.2.2) then 2 - s.1 v else s.1 v)) v
              (if v ∈ orbitSet s.2.2 (minOut s.2.2) then s.2.2.symm v else s.2.2 v) =
              arcDir T (s.2.1 (s.1 (ψ.symm v))) (ψ.symm v) (s.2.2 (ψ.symm v))
            rw [if_neg hv, if_neg hv, hψ]
    -- Helper: `refl` preserves `ord4Part`, `col 0 = 0`, `evenOri`, `compatPerms`, `wt`, and flips `can4Part`!
    have hrefl_valid : ∀ s : State,
        s.1 ∈ ord4Part k → s.1 ⟨0, by omega⟩ = 0 → s.2.1 ∈ evenOri → s.2.2 ∈ compatPerms s.1 →
        (refl s).1 ∈ ord4Part k ∧ (refl s).1 ⟨0, by omega⟩ = 0 ∧
        (refl s).2.1 ∈ evenOri ∧ (refl s).2.2 ∈ compatPerms (refl s).1 ∧
        wt (refl s) = wt s ∧ ((refl s).1 ∈ can4Part hk ↔ s.1 ∉ can4Part hk) := by
      intro s hord h0 hev hcomp
      have hcomp' := (Finset.mem_filter.mp hcomp).2
      have hord' : (refl s).1 ∈ ord4Part k := by
        rw [mem_ord4Part]; intro c
        have heq : colorClass (refl s).1 c = colorClass s.1 (-c) := by
          ext v; simp only [colorClass, refl, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
        rw [heq]; exact (mem_ord4Part.mp hord) _
      have h0' : (refl s).1 ⟨0, by omega⟩ = 0 := by simp [refl, h0]
      have hev' : (refl s).2.1 ∈ evenOri := d4Ori_refl0_even.1 s.2.1 hev
      have hc' : (refl s).2.2 ∈ compatPerms (refl s).1 := by
        simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and, refl]
        intro v
        have h1 := hcomp' (s.2.2⁻¹ v)
        have h2 : s.2.2 (s.2.2⁻¹ v) = v := Equiv.apply_symm_apply s.2.2 v
        rw [h2] at h1; linear_combination h1
      have hwt' : wt (refl s) = wt s := by
        dsimp only [wt, refl]
        refine Fintype.prod_equiv s.2.2⁻¹ _ _ (fun v => ?_)
        have h1 := hcomp' (s.2.2⁻¹ v)
        have h2 : s.2.2 (s.2.2⁻¹ v) = v := Equiv.apply_symm_apply s.2.2 v
        rw [h2] at h1
        have hsub : s.1 (s.2.2⁻¹ v) = s.1 v - 1 := by linear_combination -h1
        have hb : d4Ori (true, 0) s.2.1 (-s.1 v) = !(s.2.1 (s.1 v - 1)) := by
          simp only [d4Ori, ↓reduceIte]; congr 2; ring
        change arcDir T (d4Ori (true, 0) s.2.1 (-s.1 v)) v (s.2.2⁻¹ v) =
          arcDir T (s.2.1 (s.1 (s.2.2⁻¹ v))) (s.2.2⁻¹ v) (s.2.2 (s.2.2⁻¹ v))
        rw [h2, hsub, hb]
        cases s.2.1 (s.1 v - 1) <;> rfl
      have hflip : (refl s).1 ∈ can4Part hk ↔ s.1 ∉ can4Part hk := by
        have h1eq : colorClass (refl s).1 1 = colorClass s.1 3 := by
          ext v; simp only [colorClass, refl, Finset.mem_filter, Finset.mem_univ, true_and]
          have h31 : -(1 : ZMod 4) = 3 := by decide
          exact ⟨fun h => by linear_combination -h + h31, fun h => by linear_combination -h + h31⟩
        have h3eq : colorClass (refl s).1 3 = colorClass s.1 1 := by
          ext v; simp only [colorClass, refl, Finset.mem_filter, Finset.mem_univ, true_and]
          have h31 : -(3 : ZMod 4) = 1 := by decide
          exact ⟨fun h => by linear_combination -h + h31, fun h => by linear_combination -h + h31⟩
        have hne1 : (colorClass s.1 1).Nonempty := colorClass_nonempty hk hord 1
        have hne3 : (colorClass s.1 3).Nonempty := colorClass_nonempty hk hord 3
        have hne_m : (colorClass s.1 1).min' hne1 ≠ (colorClass s.1 3).min' hne3 := by
          intro h
          have c1 : s.1 ((colorClass s.1 1).min' hne1) = 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hne1)).2
          have c3 : s.1 ((colorClass s.1 3).min' hne3) = 3 := (Finset.mem_filter.mp (Finset.min'_mem _ hne3)).2
          rw [h] at c1; have h13 : (1 : ZMod 4) = 3 := c1.symm.trans c3; revert h13; decide
        simp only [can4Part, Finset.mem_filter, hord, hord', h0, h0', true_and]
        constructor
        · rintro ⟨ha, hb, hlt⟩ ⟨hc, hd, hlt2⟩
          rw [min'_congr h1eq, min'_congr h3eq] at hlt
          exact lt_asymm hlt hlt2
        · intro hnot
          refine ⟨h1eq.symm ▸ hne3, h3eq.symm ▸ hne1, ?_⟩
          rw [min'_congr h1eq, min'_congr h3eq]
          rcases lt_or_gt_of_ne hne_m with hlt | hgt
          · exact absurd ⟨hne1, hne3, hlt⟩ hnot
          · exact hgt
      exact ⟨hord', h0', hev', hc', hwt', hflip⟩
    -- Now invoke `sum_finset_eq_zero_of_fpf_inv` on `SMulti` with `ι`!
    refine sum_finset_eq_zero_of_fpf_inv SMulti wt ι ?_ ?_ ?_ ?_
    · intro s hs
      have hval := hι0_valid s hs
      have hneU := (Finset.mem_filter.mp hs).2
      dsimp only [ι]
      by_cases hcan : (ι₀ s).1 ∈ can4Part hk
      · rw [if_pos hcan]
        simp only [SMulti, AllS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hcan, hval.2.2.1, hval.2.2.2.1⟩, by rw [hι0_orb]; exact hneU⟩
      · rw [if_neg hcan]
        have hr := hrefl_valid (ι₀ s) hval.1 hval.2.1 hval.2.2.1 hval.2.2.2.1
        simp only [SMulti, AllS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hr.2.2.2.2.2.mpr hcan, hr.2.2.1, hr.2.2.2.1⟩, by
          dsimp only [refl]; rw [hrefl_orb, hι0_orb]; exact hneU⟩
    · intro s hs
      have hsAll := (Finset.mem_filter.mp hs).1
      have hcan_s : s.1 ∈ can4Part hk := (Finset.mem_filter.mp hsAll).2.1
      have hord_s : s.1 ∈ ord4Part k := (Finset.mem_filter.mp hcan_s).1
      have h0_s : s.1 ⟨0, by omega⟩ = 0 := (Finset.mem_filter.mp hcan_s).2.1
      have hev_s : s.2.1 ∈ evenOri := (Finset.mem_filter.mp hsAll).2.2.1
      have hcomp_s : s.2.2 ∈ compatPerms s.1 := (Finset.mem_filter.mp hsAll).2.2.2
      dsimp only [ι]
      by_cases hcan : (ι₀ s).1 ∈ can4Part hk
      · rw [if_pos hcan, hι0_invol s, if_pos hcan_s]
      · rw [if_neg hcan]
        have hev_i0 : (ι₀ s).2.1 ∈ evenOri := (hι0_valid s hs).2.2.1
        rw [hι0_comm_refl (ι₀ s) hev_i0, hι0_invol s]
        have hr := hrefl_valid s hord_s h0_s hev_s hcomp_s
        have hnot : (refl s).1 ∉ can4Part hk := fun h => hr.2.2.2.2.2.mp h hcan_s
        rw [if_neg hnot, hrefl_invol s]
    · intro s hs hEq
      have hsAll := (Finset.mem_filter.mp hs).1
      have hneU := (Finset.mem_filter.mp hs).2
      have hcan_s : s.1 ∈ can4Part hk := (Finset.mem_filter.mp hsAll).2.1
      have h0_s : s.1 ⟨0, by omega⟩ = 0 := (Finset.mem_filter.mp hcan_s).2.1
      have hcomp_s := (Finset.mem_filter.mp (Finset.mem_filter.mp hsAll).2.2.2).2
      dsimp only [ι] at hEq
      by_cases hcan : (ι₀ s).1 ∈ can4Part hk
      · rw [if_pos hcan] at hEq
        -- `ι₀ s` and `s` disagree on `K = orbitSet s.2.2 (minOut s.2.2)`!
        have hcol_eq := congrArg Prod.fst hEq
        have hperm_eq := congrArg (fun x : State => x.2.2) hEq
        set u := minOut s.2.2
        have hu_mem : u ∈ orbitSet s.2.2 u := mem_orbitSet_self (by omega) s.2.2 u
        dsimp only [ι₀] at hcol_eq hperm_eq
        split_ifs at hcol_eq hperm_eq
        · have hv := congrFun hcol_eq u
          dsimp only at hv
          rw [if_pos hu_mem] at hv
          have h2 : (2 : ZMod 4) = 0 := by linear_combination hv
          revert h2; decide
        · have hv := congrArg (fun p : Equiv.Perm (Fin (4 * k)) => p u) hperm_eq
          change (if u ∈ orbitSet s.2.2 u then s.2.2.symm u else s.2.2 u) = s.2.2 u at hv
          rw [if_pos hu_mem] at hv
          have hc1 := hcomp_s u
          have hc2 := hcomp_s (s.2.2.symm u)
          rw [Equiv.apply_symm_apply] at hc2
          have hc3 : s.1 (s.2.2 u) = s.1 (s.2.2.symm u) := by rw [hv]
          have h2 : (2 : ZMod 4) = 0 := by linear_combination -(hc1 + hc2 - hc3)
          revert h2; decide
        · have hv := congrArg (fun p : Equiv.Perm (Fin (4 * k)) => p u) hperm_eq
          change (if u ∈ orbitSet s.2.2 u then s.2.2.symm u else s.2.2 u) = s.2.2 u at hv
          rw [if_pos hu_mem] at hv
          have hc1 := hcomp_s u
          have hc2 := hcomp_s (s.2.2.symm u)
          rw [Equiv.apply_symm_apply] at hc2
          have hc3 : s.1 (s.2.2 u) = s.1 (s.2.2.symm u) := by rw [hv]
          have h2 : (2 : ZMod 4) = 0 := by linear_combination -(hc1 + hc2 - hc3)
          revert h2; decide
      · rw [if_neg hcan] at hEq
        -- `refl (ι₀ s)` and `s` disagree at `w := s.2.2 0 ∈ orbitSet s.2.2 0` (which is NOT in `K`)!
        set w : Fin (4 * k) := s.2.2 ⟨0, by omega⟩
        have hw_orb0 : w ∈ orbitSet s.2.2 ⟨0, by omega⟩ :=
          map_mem_orbitSet (by omega) s.2.2 (mem_orbitSet_self (by omega) s.2.2 ⟨0, by omega⟩)
        have hw_notK : w ∉ orbitSet s.2.2 (minOut s.2.2) := by
          intro hmem
          have h1 := (mem_orbitSet_iff_eq (by omega) s.2.2 (minOut s.2.2) w).mp hmem
          have h2 := (mem_orbitSet_iff_eq (by omega) s.2.2 ⟨0, by omega⟩ w).mp hw_orb0
          have h3 : minOut s.2.2 ∈ orbitSet s.2.2 ⟨0, by omega⟩ := by
            rw [← h2, h1]; exact mem_orbitSet_self (by omega) s.2.2 _
          exact hminOut_not s.2.2 hneU h3
        have hw_col : s.1 w = 1 := by rw [hcomp_s, h0_s]; ring
        have hcol_eq := congrFun (congrArg Prod.fst hEq) w
        have hi0_w : (ι₀ s).1 w = s.1 w := by dsimp only [ι₀]; split_ifs <;> simp [hw_notK]
        simp only [refl, hi0_w, hw_col] at hcol_eq
        revert hcol_eq; decide
    · intro s hs
      have hval := hι0_valid s hs
      dsimp only [ι]
      by_cases hcan : (ι₀ s).1 ∈ can4Part hk
      · rw [if_pos hcan]; exact hval.2.2.2.2
      · rw [if_neg hcan]
        have hr := hrefl_valid (ι₀ s) hval.1 hval.2.1 hval.2.2.1 hval.2.2.2.1
        rw [hr.2.2.2.2.1, hval.2.2.2.2]
  rw [hMulti_zero, zero_add]
  -- Part B: `∑ SSingle = H_std hk T`!
  -- First group `SSingle` by `σ` (single-cycle permutations whose induced coloring is in `can4Part hk`)!
  let cyc : Equiv.Perm (Fin (4 * k)) :=
    { toFun := fun i => ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.1 + (4 * k - 1)) % (4 * k), Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; dsimp only; rw [Nat.mod_add_mod]
        have h1 : i.1 + 1 + (4 * k - 1) = i.1 + 4 * k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun i => by
        ext; dsimp only; rw [Nat.mod_add_mod]
        have h1 : i.1 + (4 * k - 1) + 1 = i.1 + 4 * k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
  have hcyc_pow : ∀ (m : ℕ) (i : Fin (4 * k)), (cyc ^ m) i = ⟨(i.1 + m) % (4 * k), Nat.mod_lt _ (by omega)⟩ := by
    intro m; induction m with
    | zero => intro i; ext; simp [Nat.mod_eq_of_lt i.2]
    | succ m ih =>
      intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih]; ext
      simp only [cyc, Equiv.coe_fn_mk]; rw [Nat.mod_add_mod, Nat.add_assoc]
  -- Every `q : Perm (Fin (4*k))` with `q 0 = 0` determines a unique coloring `colOfQ q v := ((q.symm v).1 : ZMod 4)`
  -- and single-cycle perm `σOfQ q := (q.symm.trans cyc).trans q`!
  let colOfQ (q : Equiv.Perm (Fin (4 * k))) : Fin (4 * k) → ZMod 4 := fun v => ((q.symm v).1 : ZMod 4)
  let σOfQ (q : Equiv.Perm (Fin (4 * k))) : Equiv.Perm (Fin (4 * k)) := (q.symm.trans cyc).trans q
  let canHamByCol : Finset (Equiv.Perm (Fin (4 * k))) :=
    Finset.univ.filter (fun q => q ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ colOfQ q ∈ can4Part hk)
  have hcolOfQ_ord : ∀ q : Equiv.Perm (Fin (4 * k)), colOfQ q ∈ ord4Part k := fun q => by
    rw [mem_ord4Part]; intro c
    have hbij : (colorClass (colOfQ q) c).card =
        (Finset.univ.filter (fun i : Fin (4 * k) => (i.1 : ZMod 4) = c)).card := by
      refine Finset.card_bij (fun v _ => q.symm v)
        (fun v hv => by simpa [colorClass, colOfQ] using hv)
        (fun _ _ _ _ h => q.symm.injective h)
        (fun i hi => ⟨q i, by simpa [colorClass, colOfQ] using hi, Equiv.symm_apply_apply q i⟩)
    rw [hbij]
    have hbij2 : (Finset.univ.filter (fun i : Fin (4 * k) => (i.1 : ZMod 4) = c)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i _ => ⟨i.1 / 4, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h1 i₂ h2 heq => by
          have hc1 : (i₁.1 : ZMod 4) = c := (Finset.mem_filter.mp h1).2
          have hc2 : (i₂.1 : ZMod 4) = c := (Finset.mem_filter.mp h2).2
          have h1m : i₁.1 % 4 = c.val := by
            have := congrArg ZMod.val hc1; simpa [ZMod.val_natCast] using this
          have h2m : i₂.1 % 4 = c.val := by
            have := congrArg ZMod.val hc2; simpa [ZMod.val_natCast] using this
          have hdiv : i₁.1 / 4 = i₂.1 / 4 := congrArg Fin.val heq
          ext; omega)
        (fun j _ => by
          have hlt : 4 * j.1 + c.val < 4 * k := by have := c.val_lt; omega
          refine ⟨⟨4 * j.1 + c.val, hlt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add, Nat.cast_mul]
            have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
            rw [h4, zero_mul, zero_add, ZMod.natCast_zmod_val]
          · ext; dsimp only; have := c.val_lt; omega)
    rw [hbij2, Finset.card_univ, Fintype.card_fin]
  have hσOfQ_pow : ∀ (q : Equiv.Perm (Fin (4 * k))) (m : ℕ) (v : Fin (4 * k)),
      ((σOfQ q) ^ m) v = q ((cyc ^ m) (q.symm v)) := fun q m => by
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp [σOfQ]
  -- Step B1: `∑ SSingle = ∑ q ∈ canHamByCol, ∑ b ∈ evenOri, hamCycMatch hk T q b`
  have hB1 : (∑ s ∈ SSingle, wt s) = ∑ q ∈ canHamByCol, ∑ b ∈ evenOri, hamCycMatch hk T q b := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij'
      (fun s hs =>
        (permOfOrbit0 (by omega) s.2.2 (fun v => by
          have h := (Finset.mem_filter.mp hs).2; rw [h]; exact Finset.mem_univ v), s.2.1))
      (fun qb _ => (colOfQ qb.1, qb.2, σOfQ qb.1))
      (fun s hs => by
        have hsAll := (Finset.mem_filter.mp hs).1
        have hcan := (Finset.mem_filter.mp hsAll).2.1
        have h0 := (Finset.mem_filter.mp hcan).2.1
        have hev := (Finset.mem_filter.mp hsAll).2.2.1
        have hcomp := (Finset.mem_filter.mp (Finset.mem_filter.mp hsAll).2.2.2).2
        have horb : ∀ v, v ∈ orbitSet s.2.2 ⟨0, by omega⟩ := fun v => by
          have h := (Finset.mem_filter.mp hs).2; rw [h]; exact Finset.mem_univ v
        let q := permOfOrbit0 (by omega) s.2.2 horb
        have hcol_eq : colOfQ q = s.1 := by
          have hcol_pow : ∀ m : ℕ, s.1 ((s.2.2 ^ m) ⟨0, by omega⟩) = (m : ZMod 4) := fun m => by
            induction m with
            | zero => simp [h0]
            | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hcomp, ih, Nat.cast_succ]
          funext v
          have hv : q (q.symm v) = v := Equiv.apply_symm_apply q v
          change ((q.symm v).1 : ZMod 4) = s.1 v
          conv_rhs => rw [← hv]
          exact (hcol_pow (q.symm v).1).symm
        simp only [Finset.mem_product, canHamByCol, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨by show (s.2.2 ^ 0) ⟨0, by omega⟩ = ⟨0, by omega⟩; simp, hcol_eq.symm ▸ hcan⟩, hev⟩)
      (fun qb hqb => by
        rcases Finset.mem_product.mp hqb with ⟨hq, hb⟩
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq0, hcan⟩
        have hcomp : σOfQ qb.1 ∈ compatPerms (colOfQ qb.1) := by
          simp only [compatPerms, Finset.mem_filter, Finset.mem_univ, true_and, σOfQ, colOfQ,
            Equiv.trans_apply, Equiv.symm_apply_apply, cyc, Equiv.coe_fn_mk]
          intro v
          have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
          by_cases hlt : (qb.1.symm v).1 + 1 < 4 * k
          · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
          · have heq : (qb.1.symm v).1 + 1 = 4 * k := by omega
            rw [heq, Nat.mod_self, Nat.cast_zero]
            have hcast : (((qb.1.symm v).1 + 1 : ℕ) : ZMod 4) = ((4 * k : ℕ) : ZMod 4) := by rw [heq]
            rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, h4, zero_mul] at hcast
            exact hcast.symm
        have horb_univ : orbitSet (σOfQ qb.1) ⟨0, by omega⟩ = Finset.univ := by
          ext v; simp only [orbitSet, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          refine ⟨qb.1.symm v, ?_⟩
          rw [hσOfQ_pow, hcyc_pow]
          have hq0' : qb.1.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := qb.1.injective (by simp [hq0])
          rw [hq0']; simp [Nat.mod_eq_of_lt (qb.1.symm v).2]
        simp only [SSingle, AllS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hcan, hb, hcomp⟩, horb_univ⟩)
      (fun s hs => by
        have hsAll := (Finset.mem_filter.mp hs).1
        have hcan := (Finset.mem_filter.mp hsAll).2.1
        have h0 := (Finset.mem_filter.mp hcan).2.1
        have hcomp := (Finset.mem_filter.mp (Finset.mem_filter.mp hsAll).2.2.2).2
        have horb : ∀ v, v ∈ orbitSet s.2.2 ⟨0, by omega⟩ := fun v => by
          have h := (Finset.mem_filter.mp hs).2; rw [h]; exact Finset.mem_univ v
        let q := permOfOrbit0 (by omega) s.2.2 horb
        have hq_apply : ∀ i : Fin (4 * k), q i = (s.2.2 ^ i.1) ⟨0, by omega⟩ := fun _ => rfl
        have hpow4k : (s.2.2 ^ (4 * k)) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
          (single_orbit_props (by omega) s.2.2 ⟨0, by omega⟩ horb).2
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · have hcol_pow : ∀ m : ℕ, s.1 ((s.2.2 ^ m) ⟨0, by omega⟩) = (m : ZMod 4) := fun m => by
            induction m with
            | zero => simp [h0]
            | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hcomp, ih, Nat.cast_succ]
          funext v
          have hv : q (q.symm v) = v := Equiv.apply_symm_apply q v
          change ((q.symm v).1 : ZMod 4) = s.1 v
          conv_rhs => rw [← hv]
          exact (hcol_pow (q.symm v).1).symm
        · apply Equiv.ext; intro v
          have hv : q (q.symm v) = v := Equiv.apply_symm_apply q v
          show q (cyc (q.symm v)) = s.2.2 v
          conv_rhs => rw [← hv]
          rw [hq_apply, hq_apply]
          simp only [cyc, Equiv.coe_fn_mk]
          by_cases hlt : (q.symm v).1 + 1 < 4 * k
          · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
          · have heq : (q.symm v).1 + 1 = 4 * k := by omega
            rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
            conv_lhs => rw [← hpow4k]
            rw [← Equiv.Perm.mul_apply, ← pow_succ', heq])
      (fun qb hqb => by
        rcases Finset.mem_product.mp hqb with ⟨hq, _⟩
        have hq0 := (Finset.mem_filter.mp hq).2.1
        have hq0' : qb.1.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := qb.1.injective (by simp [hq0])
        refine Prod.ext ?_ rfl
        apply Equiv.ext; intro i
        show ((σOfQ qb.1) ^ i.1) ⟨0, by omega⟩ = qb.1 i
        rw [hσOfQ_pow, hq0', hcyc_pow]
        simp [Nat.mod_eq_of_lt i.2])
      (fun s hs => by
        have hsAll := (Finset.mem_filter.mp hs).1
        have hcan := (Finset.mem_filter.mp hsAll).2.1
        have h0 := (Finset.mem_filter.mp hcan).2.1
        have hcomp := (Finset.mem_filter.mp (Finset.mem_filter.mp hsAll).2.2.2).2
        have horb : ∀ v, v ∈ orbitSet s.2.2 ⟨0, by omega⟩ := fun v => by
          have h := (Finset.mem_filter.mp hs).2; rw [h]; exact Finset.mem_univ v
        let q := permOfOrbit0 (by omega) s.2.2 horb
        have hq_apply : ∀ i : Fin (4 * k), q i = (s.2.2 ^ i.1) ⟨0, by omega⟩ := fun _ => rfl
        have hpow4k : (s.2.2 ^ (4 * k)) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
          (single_orbit_props (by omega) s.2.2 ⟨0, by omega⟩ horb).2
        have hcol_pow : ∀ m : ℕ, s.1 ((s.2.2 ^ m) ⟨0, by omega⟩) = (m : ZMod 4) := fun m => by
          induction m with
          | zero => simp [h0]
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hcomp, ih, Nat.cast_succ]
        dsimp only [wt, hamCycMatch]
        refine (Fintype.prod_equiv q _ _ (fun i => ?_)).symm
        have hqnext : q ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ = s.2.2 (q i) := by
          rw [hq_apply, hq_apply]; dsimp only
          by_cases hlt : i.1 + 1 < 4 * k
          · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
          · have heq : i.1 + 1 = 4 * k := by omega
            rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
            conv_lhs => rw [← hpow4k]
            rw [← Equiv.Perm.mul_apply, ← pow_succ', heq]
        have hcol_i : s.1 (q i) = (i.1 : ZMod 4) := hcol_pow i.1
        change arcDir T (s.2.1 (i.1 : ZMod 4)) (q i) (q ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) =
          arcDir T (s.2.1 (s.1 (q i))) (q i) (s.2.2 (q i))
        rw [hcol_i, hqnext])
  rw [hB1]
  -- Step B2: `canHamByCol` and `canHamCyc hk` are two transversals of the same 2-element `{q, rev q}` orbits!
  let revQ (q : Equiv.Perm (Fin (4 * k))) : Equiv.Perm (Fin (4 * k)) := (revPermFin (by omega)).trans q
  have hrevQ_invol : ∀ q, revQ (revQ q) = q := fun q => by
    apply Equiv.ext; intro i; simp only [revQ, Equiv.trans_apply]
    congr 1; exact Equiv.symm_apply_apply (revPermFin (by omega)) i
  have hrevQ_0 : ∀ q, q ⟨0, by omega⟩ = ⟨0, by omega⟩ → revQ q ⟨0, by omega⟩ = ⟨0, by omega⟩ := fun q h0 => by
    simp [revQ, revPermFin, h0]
  have hrevQ_flip_canHam : ∀ q, q ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      (revQ q ∈ canHamCyc hk ↔ q ∉ canHamCyc hk) := fun q h0 => by
    have h1 : revQ q ⟨1, by omega⟩ = q ⟨4 * k - 1, by omega⟩ := by
      simp only [revQ, Equiv.trans_apply, revPermFin, Equiv.coe_fn_mk]
      congr 1; ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
    have h2 : revQ q ⟨4 * k - 1, by omega⟩ = q ⟨1, by omega⟩ := by
      simp only [revQ, Equiv.trans_apply, revPermFin, Equiv.coe_fn_mk]
      congr 1; ext; dsimp only
      have : 4 * k - (4 * k - 1) = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hne : q ⟨1, by omega⟩ ≠ q ⟨4 * k - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val (q.injective h); dsimp only at this; omega
    simp only [canHamCyc, Finset.mem_filter, Finset.mem_univ, true_and, h0, hrevQ_0 q h0, h1, h2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  have hrevQ_flip_byCol : ∀ q, q ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      (revQ q ∈ canHamByCol ↔ q ∉ canHamByCol) := fun q h0 => by
    have hcol_rev : colOfQ (revQ q) = fun v => -(colOfQ q v) := by
      funext v
      have hsymm : (revQ q).symm v = revPermFin (by omega) (q.symm v) := by
        simp [revQ]; rfl
      simp only [colOfQ, hsymm, revPermFin, Equiv.coe_fn_mk]
      by_cases hz : (q.symm v).1 = 0
      · simp [hz]
      · have hlt : 4 * k - (q.symm v).1 < 4 * k := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hsum : (4 * k - (q.symm v).1) + (q.symm v).1 = 4 * k := by omega
        have hcast : (((4 * k - (q.symm v).1) + (q.symm v).1 : ℕ) : ZMod 4) = ((4 * k : ℕ) : ZMod 4) := by rw [hsum]
        have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
        rw [Nat.cast_add, Nat.cast_mul, h4, zero_mul] at hcast
        linear_combination hcast
    have hord := hcolOfQ_ord q
    have hord' := hcolOfQ_ord (revQ q)
    have h0c : colOfQ q ⟨0, by omega⟩ = 0 := by
      have : q.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := q.injective (by simp [h0])
      simp [colOfQ, this]
    have h0c' : colOfQ (revQ q) ⟨0, by omega⟩ = 0 := by rw [hcol_rev]; simp [h0c]
    have h1eq : colorClass (colOfQ (revQ q)) 1 = colorClass (colOfQ q) 3 := by
      ext v; rw [hcol_rev]; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have h31 : -(1 : ZMod 4) = 3 := by decide
      exact ⟨fun h => by linear_combination -h + h31, fun h => by linear_combination -h + h31⟩
    have h3eq : colorClass (colOfQ (revQ q)) 3 = colorClass (colOfQ q) 1 := by
      ext v; rw [hcol_rev]; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have h31 : -(3 : ZMod 4) = 1 := by decide
      exact ⟨fun h => by linear_combination -h + h31, fun h => by linear_combination -h + h31⟩
    have hne1 : (colorClass (colOfQ q) 1).Nonempty := colorClass_nonempty hk hord 1
    have hne3 : (colorClass (colOfQ q) 3).Nonempty := colorClass_nonempty hk hord 3
    have hne_m : (colorClass (colOfQ q) 1).min' hne1 ≠ (colorClass (colOfQ q) 3).min' hne3 := by
      intro h
      have c1 : colOfQ q ((colorClass (colOfQ q) 1).min' hne1) = 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hne1)).2
      have c3 : colOfQ q ((colorClass (colOfQ q) 3).min' hne3) = 3 := (Finset.mem_filter.mp (Finset.min'_mem _ hne3)).2
      rw [h] at c1; have h13 : (1 : ZMod 4) = 3 := c1.symm.trans c3; revert h13; decide
    simp only [canHamByCol, can4Part, Finset.mem_filter, Finset.mem_univ, true_and,
      h0, hrevQ_0 q h0, hord, hord', h0c, h0c']
    constructor
    · rintro ⟨ha, hb, hlt⟩ ⟨hc, hd, hlt2⟩
      rw [min'_congr h1eq, min'_congr h3eq] at hlt
      exact lt_asymm hlt hlt2
    · intro hnot
      refine ⟨h1eq.symm ▸ hne3, h3eq.symm ▸ hne1, ?_⟩
      rw [min'_congr h1eq, min'_congr h3eq]
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · exact absurd ⟨hne1, hne3, hlt⟩ hnot
      · exact hgt
  unfold H_std
  refine Finset.sum_bij'
    (fun q _ => if q ∈ canHamCyc hk then q else revQ q)
    (fun q _ => if q ∈ canHamByCol then q else revQ q)
    (fun q hq => by
      have h0 := (Finset.mem_filter.mp hq).2.1
      split_ifs with h
      · exact h
      · exact (hrevQ_flip_canHam q h0).mpr h)
    (fun q hq => by
      have h0 := (Finset.mem_filter.mp hq).2.1
      split_ifs with h
      · exact h
      · exact (hrevQ_flip_byCol q h0).mpr h)
    (fun q hq => by
      have h0 := (Finset.mem_filter.mp hq).2.1
      by_cases h : q ∈ canHamCyc hk
      · simp [h, hq]
      · simp only [h, ↓reduceIte]
        have hnot : revQ q ∉ canHamByCol := fun hr => (hrevQ_flip_byCol q h0).mp hr hq
        rw [if_neg hnot, hrevQ_invol])
    (fun q hq => by
      have h0 := (Finset.mem_filter.mp hq).2.1
      by_cases h : q ∈ canHamByCol
      · simp [h, hq]
      · simp only [h, ↓reduceIte]
        have hnot : revQ q ∉ canHamCyc hk := fun hr => (hrevQ_flip_canHam q h0).mp hr hq
        rw [if_neg hnot, hrevQ_invol])
    (fun q _ => by
      split_ifs
      · rfl
      · exact (hamCycSum_rev hk T q).symm)

/-! ### 5. Link 4: Single-Arc-Flip Invariance & Transitive Base Case (`H_std(T) = 0`) -/

/-- Set of `ZMod 4` partial sums `{b₀, b₀ + c(π 0), ..., b₀ + ∑ c(π j)}` of a step sequence `c ∘ π`. -/
def partialSumsSet {r : ℕ} (b₀ : ZMod 4) (c : Fin r → ZMod 4) (π : Equiv.Perm (Fin r)) :
    Finset (ZMod 4) :=
  Finset.univ.image (fun m : Fin (r + 1) =>
    b₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m.1), c (π j))

/-- **Core Combinatorial Parity Lemma (Theorem 1.12, Link 4):**
For every `r : ℕ`, `b₀ : ZMod 4`, and `c : Fin r → ZMod 4`, the number of permutations
`π ∈ S_r` whose `ZMod 4` partial sums hit at least `3` distinct residues is ALWAYS EVEN. -/
theorem partialSumsMod4_even (r : ℕ) (b₀ : ZMod 4) (c : Fin r → ZMod 4) :
    (∑ π : Equiv.Perm (Fin r),
      if 3 ≤ (partialSumsSet b₀ c π).card then (1 : ZMod 2) else 0) = 0 := by
  -- Shift-invariance: `(partialSumsSet b₀ c π).card = (partialSumsSet 0 c π).card`
  have hshift : ∀ π : Equiv.Perm (Fin r),
      (partialSumsSet b₀ c π).card = (partialSumsSet 0 c π).card := fun π => by
    have heq : partialSumsSet b₀ c π = (partialSumsSet 0 c π).image (fun x => b₀ + x) := by
      ext z; simp only [partialSumsSet, Finset.mem_image, Finset.mem_univ, true_and, zero_add]
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨_, ⟨m, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => by linear_combination h)]
  simp_rw [hshift]
  -- Case 1: `r ≤ 1` -> `card ≤ r + 1 ≤ 2 < 3`
  by_cases hr1 : r ≤ 1
  · refine Finset.sum_eq_zero (fun π _ => ?_)
    have hle : (partialSumsSet 0 c π).card ≤ 2 := by
      have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (r + 1))))
        (f := fun m : Fin (r + 1) => 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m.1), c (π j))
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      change (Finset.univ.image (fun m : Fin (r + 1) =>
        0 + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m.1), c (π j))).card ≤ 2
      omega
    rw [if_neg (by omega)]
  -- Case 2: `c` is NOT injective -> `∃ i ≠ j, c i = c j` -> left swap involution!
  by_cases hinj : Function.Injective c
  · -- Case 3: `c : Fin r → ZMod 4` is INJECTIVE, so `r ∈ {2, 3, 4}`!
    have hr_le : r ≤ 4 := by
      have := Fintype.card_le_of_injective c hinj
      simpa using this
    have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · -- `r = 2`: `π ↦ π * swap 0 1` is an FPF involution preserving `3 ≤ card`!
      refine sum_finset_eq_zero_of_fpf_inv Finset.univ _
        (fun π => π * Equiv.swap (0 : Fin 2) 1)
        (fun _ _ => Finset.mem_univ _)
        (fun π _ => by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
        (fun π _ h => by
          have h0 := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h0
          exact absurd (π.injective h0) (by decide))
        (fun π _ => by
          have hcard2 : ∀ σ : Equiv.Perm (Fin 2),
              (3 ≤ (partialSumsSet 0 c σ).card) ↔
                (c (σ 0) ≠ 0 ∧ c (σ 1) ≠ 0 ∧ c (σ 0) + c (σ 1) ≠ 0) := fun σ => by
            have hset : partialSumsSet 0 c σ = ({0, c (σ 0), c (σ 0) + c (σ 1)} : Finset (ZMod 4)) := by
              ext x; simp only [partialSumsSet, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, zero_add]
              constructor
              · rintro ⟨m, rfl⟩
                fin_cases m
                · left; simp
                · right; left
                  have : Finset.univ.filter (fun j : Fin 2 => j.1 < 1) = {0} := by decide
                  rw [this]; simp
                · right; right
                  have : Finset.univ.filter (fun j : Fin 2 => j.1 < 2) = {0, 1} := by decide
                  rw [this]; simp
              · rintro (rfl | rfl | rfl)
                · exact ⟨⟨0, by omega⟩, by simp⟩
                · refine ⟨⟨1, by omega⟩, ?_⟩
                  have : Finset.univ.filter (fun j : Fin 2 => j.1 < 1) = {0} := by decide
                  dsimp only; rw [this]; simp
                · refine ⟨⟨2, by omega⟩, ?_⟩
                  have : Finset.univ.filter (fun j : Fin 2 => j.1 < 2) = {0, 1} := by decide
                  dsimp only; rw [this]; simp
            rw [hset]
            generalize c (σ 0) = a, c (σ 1) = b
            revert a b; decide
          have hiff : (3 ≤ (partialSumsSet 0 c (π * Equiv.swap 0 1)).card) ↔
              (3 ≤ (partialSumsSet 0 c π).card) := by
            rw [hcard2, hcard2]
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
            tauto
          simp only [hiff])
    · -- `r = 3`, `c : Fin 3 → ZMod 4` injective!
      by_cases hz : ∃ i₀ : Fin 3, c i₀ = 0
      · -- Some `i₀` has `c i₀ = 0`: swap the other two indices `j₁, j₂` on the LEFT!
        rcases hz with ⟨i₀, hi0⟩
        let j₁ : Fin 3 := if i₀ = 0 then 1 else 0
        let j₂ : Fin 3 := if i₀ = 2 then 1 else 2
        have hne12 : j₁ ≠ j₂ := by fin_cases i₀ <;> decide
        have hne10 : j₁ ≠ i₀ := by fin_cases i₀ <;> decide
        have hne20 : j₂ ≠ i₀ := by fin_cases i₀ <;> decide
        have hcard3_zero : ∀ σ : Equiv.Perm (Fin 3),
            (3 ≤ (partialSumsSet 0 c σ).card) ↔ (c j₁ + c j₂ ≠ 0) := fun σ => by
          have ha_ne : c j₁ ≠ 0 := fun h => hne10 (hinj (h.trans hi0.symm))
          have hb_ne : c j₂ ≠ 0 := fun h => hne20 (hinj (h.trans hi0.symm))
          have hab_ne : c j₁ ≠ c j₂ := fun h => hne12 (hinj h)
          have hset : partialSumsSet 0 c σ =
              ({0, c (σ 0), c (σ 0) + c (σ 1), c (σ 0) + c (σ 1) + c (σ 2)} : Finset (ZMod 4)) := by
            ext x; simp only [partialSumsSet, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, zero_add]
            constructor
            · rintro ⟨m, rfl⟩; fin_cases m
              · left; simp
              · right; left
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 1) = {0} := by decide
                rw [this]; simp
              · right; right; left
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 2) = {0, 1} := by decide
                rw [this]; simp
              · right; right; right
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 3) = {0, 1, 2} := by decide
                rw [this]; simp [add_assoc]
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨⟨0, by omega⟩, by simp⟩
              · refine ⟨⟨1, by omega⟩, ?_⟩
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 1) = {0} := by decide
                dsimp only; rw [this]; simp
              · refine ⟨⟨2, by omega⟩, ?_⟩
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 2) = {0, 1} := by decide
                dsimp only; rw [this]; simp
              · refine ⟨⟨3, by omega⟩, ?_⟩
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 3) = {0, 1, 2} := by decide
                dsimp only; rw [this]; simp [add_assoc]
          rw [hset]
          have htri : (σ 0 = i₀ ∧ ((σ 1 = j₁ ∧ σ 2 = j₂) ∨ (σ 1 = j₂ ∧ σ 2 = j₁))) ∨
              (σ 1 = i₀ ∧ ((σ 0 = j₁ ∧ σ 2 = j₂) ∨ (σ 0 = j₂ ∧ σ 2 = j₁))) ∨
              (σ 2 = i₀ ∧ ((σ 0 = j₁ ∧ σ 1 = j₂) ∨ (σ 0 = j₂ ∧ σ 1 = j₁))) := by
            have hall : ∀ x : Fin 3, x = i₀ ∨ x = j₁ ∨ x = j₂ := by
              intro x; fin_cases i₀ <;> fin_cases x <;> decide
            have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
            have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
            have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
            rcases hall (σ 0) with h0 | h0 | h0 <;> rcases hall (σ 1) with h1 | h1 | h1 <;>
              rcases hall (σ 2) with h2 | h2 | h2 <;> simp_all
          rcases htri with ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩ | ⟨h2, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ <;>
            (rw [h0, h1, h2, hi0]; generalize c j₁ = a, c j₂ = b at ha_ne hb_ne hab_ne ⊢; revert a b ha_ne hb_ne hab_ne; decide)
        refine sum_finset_eq_zero_of_fpf_inv Finset.univ _
          (fun π => Equiv.swap j₁ j₂ * π)
          (fun _ _ => Finset.mem_univ _)
          (fun π _ => by rw [← mul_assoc, Equiv.swap_mul_self, one_mul])
          (fun π _ h => by
            have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p (π.symm j₁)) h
            simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h0
            exact hne12 h0.symm)
          (fun π _ => by simp only [hcard3_zero])
      · -- No `i` has `c i = 0`: ALL `3! = 6` permutations hit `≥ 3` residues!
        push Not at hz
        have hall3 : ∀ π : Equiv.Perm (Fin 3), 3 ≤ (partialSumsSet 0 c π).card := fun π => by
          have hset : partialSumsSet 0 c π =
              ({0, c (π 0), c (π 0) + c (π 1), c (π 0) + c (π 1) + c (π 2)} : Finset (ZMod 4)) := by
            ext x; simp only [partialSumsSet, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, zero_add]
            constructor
            · rintro ⟨m, rfl⟩; fin_cases m
              · left; simp
              · right; left
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 1) = {0} := by decide
                rw [this]; simp
              · right; right; left
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 2) = {0, 1} := by decide
                rw [this]; simp
              · right; right; right
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 3) = {0, 1, 2} := by decide
                rw [this]; simp [add_assoc]
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨⟨0, by omega⟩, by simp⟩
              · refine ⟨⟨1, by omega⟩, ?_⟩
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 1) = {0} := by decide
                dsimp only; rw [this]; simp
              · refine ⟨⟨2, by omega⟩, ?_⟩
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 2) = {0, 1} := by decide
                dsimp only; rw [this]; simp
              · refine ⟨⟨3, by omega⟩, ?_⟩
                have : Finset.univ.filter (fun j : Fin 3 => j.1 < 3) = {0, 1, 2} := by decide
                dsimp only; rw [this]; simp [add_assoc]
          rw [hset]
          have ha := hz (π 0); have hb := hz (π 1); have hc' := hz (π 2)
          have hab : c (π 0) ≠ c (π 1) := fun h => absurd (π.injective (hinj h)) (by decide)
          have hac : c (π 0) ≠ c (π 2) := fun h => absurd (π.injective (hinj h)) (by decide)
          have hbc : c (π 1) ≠ c (π 2) := fun h => absurd (π.injective (hinj h)) (by decide)
          generalize c (π 0) = a, c (π 1) = b, c (π 2) = d at ha hb hc' hab hac hbc ⊢
          revert a b d ha hb hc' hab hac hbc; decide
        have hsum : (∑ π : Equiv.Perm (Fin 3),
            if 3 ≤ (partialSumsSet 0 c π).card then (1 : ZMod 2) else 0) =
            ∑ _π : Equiv.Perm (Fin 3), (1 : ZMod 2) :=
          Finset.sum_congr rfl (fun π _ => if_pos (hall3 π))
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        decide
    · -- `r = 4`, `c : Fin 4 → ZMod 4` injective (hence bijection!): ALL `4! = 24` permutations hit `≥ 3` residues!
      have hall4 : ∀ π : Equiv.Perm (Fin 4), 3 ≤ (partialSumsSet 0 c π).card := fun π => by
        have hset : partialSumsSet 0 c π =
            ({0, c (π 0), c (π 0) + c (π 1), c (π 0) + c (π 1) + c (π 2),
              c (π 0) + c (π 1) + c (π 2) + c (π 3)} : Finset (ZMod 4)) := by
          ext x; simp only [partialSumsSet, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, zero_add]
          constructor
          · rintro ⟨m, rfl⟩; fin_cases m
            · left; simp
            · right; left
              have : Finset.univ.filter (fun j : Fin 4 => j.1 < 1) = {0} := by decide
              rw [this]; simp
            · right; right; left
              have : Finset.univ.filter (fun j : Fin 4 => j.1 < 2) = {0, 1} := by decide
              rw [this]; simp
            · right; right; right; left
              have : Finset.univ.filter (fun j : Fin 4 => j.1 < 3) = {0, 1, 2} := by decide
              rw [this]; simp [add_assoc]
            · right; right; right; right
              have : Finset.univ.filter (fun j : Fin 4 => j.1 < 4) = {0, 1, 2, 3} := by decide
              rw [this]; simp [add_assoc]
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨⟨0, by omega⟩, by simp⟩
            · refine ⟨⟨1, by omega⟩, ?_⟩
              have : Finset.univ.filter (fun j : Fin 4 => j.1 < 1) = {0} := by decide
              dsimp only; rw [this]; simp
            · refine ⟨⟨2, by omega⟩, ?_⟩
              have : Finset.univ.filter (fun j : Fin 4 => j.1 < 2) = {0, 1} := by decide
              dsimp only; rw [this]; simp
            · refine ⟨⟨3, by omega⟩, ?_⟩
              have : Finset.univ.filter (fun j : Fin 4 => j.1 < 3) = {0, 1, 2} := by decide
              dsimp only; rw [this]; simp [add_assoc]
            · refine ⟨⟨4, by omega⟩, ?_⟩
              have : Finset.univ.filter (fun j : Fin 4 => j.1 < 4) = {0, 1, 2, 3} := by decide
              dsimp only; rw [this]; simp [add_assoc]
        rw [hset]
        have h01 : c (π 0) ≠ c (π 1) := fun h => absurd (π.injective (hinj h)) (by decide)
        have h02 : c (π 0) ≠ c (π 2) := fun h => absurd (π.injective (hinj h)) (by decide)
        have h03 : c (π 0) ≠ c (π 3) := fun h => absurd (π.injective (hinj h)) (by decide)
        have h12 : c (π 1) ≠ c (π 2) := fun h => absurd (π.injective (hinj h)) (by decide)
        have h13 : c (π 1) ≠ c (π 3) := fun h => absurd (π.injective (hinj h)) (by decide)
        have h23 : c (π 2) ≠ c (π 3) := fun h => absurd (π.injective (hinj h)) (by decide)
        generalize c (π 0) = a, c (π 1) = b, c (π 2) = d, c (π 3) = e at h01 h02 h03 h12 h13 h23 ⊢
        -- 4 distinct elements of `ZMod 4` always yield ≥ 3 distinct prefix sums!
        have h3 : ∀ x y z : ZMod 4, x ≠ y → x ≠ z → y ≠ z →
            x ∈ ({0, a, a + b, a + b + d, a + b + d + e} : Finset (ZMod 4)) →
            y ∈ ({0, a, a + b, a + b + d, a + b + d + e} : Finset (ZMod 4)) →
            z ∈ ({0, a, a + b, a + b + d, a + b + d + e} : Finset (ZMod 4)) →
            3 ≤ ({0, a, a + b, a + b + d, a + b + d + e} : Finset (ZMod 4)).card := by
          intro x y z hxy hxz hyz hx hy hz
          have hsub : ({x, y, z} : Finset (ZMod 4)) ⊆ {0, a, a + b, a + b + d, a + b + d + e} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hx
            · rcases Finset.mem_insert.mp hw with rfl | hw
              · exact hy
              · rw [Finset.mem_singleton.mp hw]; exact hz
          have hcard3 : ({x, y, z} : Finset (ZMod 4)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
            simp [hxy, hxz]
          linarith [Finset.card_le_card hsub]
        by_cases ha0 : a = 0
        · subst ha0
          by_cases hbd : b + d = 0
          · have he : e = 0 + b + d + e := by rw [zero_add, hbd, zero_add]
            exact h3 0 b e h01 h03 h13
              (by simp) (by simp) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he)))))
          · exact h3 0 b (b + d) h01 (Ne.symm hbd) (fun h => h02 (by linear_combination h))
              (by simp) (by simp) (by simp)
        · by_cases hb0 : b = 0
          · subst hb0
            by_cases had : a + d = 0
            · have he : e = a + 0 + d + e := by rw [add_zero, had, zero_add]
              exact h3 0 a e (Ne.symm ha0) h13 h03
                (by simp) (by simp) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he)))))
            · exact h3 0 a (a + d) (Ne.symm ha0) (Ne.symm had) (fun h => h12 (by linear_combination h))
                (by simp) (by simp) (by simp)
          · by_cases hab : a + b = 0
            · by_cases hd0 : d = 0
              · subst hd0
                have he : e = a + b + 0 + e := by rw [hab, zero_add, zero_add]
                exact h3 0 a e (Ne.symm ha0) h23 h03
                  (by simp) (by simp) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he)))))
              · have hd' : d = a + b + d := by rw [hab, zero_add]
                exact h3 0 a d (Ne.symm ha0) (Ne.symm hd0) h02
                  (by simp) (by simp) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hd')))))
            · exact h3 0 a (a + b) (Ne.symm ha0) (Ne.symm hab) (fun h => hb0 (by linear_combination -h))
                (by simp) (by simp) (by simp)
      have hsum : (∑ π : Equiv.Perm (Fin 4),
          if 3 ≤ (partialSumsSet 0 c π).card then (1 : ZMod 2) else 0) =
          ∑ _π : Equiv.Perm (Fin 4), (1 : ZMod 2) :=
        Finset.sum_congr rfl (fun π _ => if_pos (hall4 π))
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      show (Nat.factorial 4 : ZMod 2) = 0; decide
  · -- Not injective: `∃ i ≠ j, c i = c j` -> left swap involution!
    unfold Function.Injective at hinj
    push Not at hinj
    rcases hinj with ⟨i, j, hcij, hne⟩
    refine sum_finset_eq_zero_of_fpf_inv Finset.univ _
      (fun π => Equiv.swap i j * π)
      (fun _ _ => Finset.mem_univ _)
      (fun π _ => by rw [← mul_assoc, Equiv.swap_mul_self, one_mul])
      (fun π _ h => by
        have h0 := congrArg (fun p : Equiv.Perm (Fin r) => p (π.symm i)) h
        simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h0
        exact hne h0.symm)
      (fun π _ => by
        have hceq : ∀ x : Fin r, c ((Equiv.swap i j * π) x) = c (π x) := fun x => by
          simp only [Equiv.Perm.mul_apply]
          by_cases h1 : π x = i
          · rw [h1, Equiv.swap_apply_left, hcij]
          · by_cases h2 : π x = j
            · rw [h2, Equiv.swap_apply_right, hcij]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hset : partialSumsSet 0 c (Equiv.swap i j * π) = partialSumsSet 0 c π := by
          unfold partialSumsSet; simp_rw [hceq]
        rw [hset])

/-- Exact Boolean Möbius coefficient: for any subset `R : Finset (ZMod 4)`,
`∑ b ∈ evenOri, (if ∀ r ∈ R, b r = false then 1 else 0) = if 3 ≤ R.card then 1 else 0` in `ZMod 2`. -/
private lemma evenOri_zeroOn_parity (R : Finset (ZMod 4)) :
    (∑ b ∈ evenOri, if ∀ r ∈ R, b r = false then (1 : ZMod 2) else 0) =
      if 3 ≤ R.card then 1 else 0 := by
  let oriOf4 (b0 b1 b2 b3 : Bool) : ZMod 4 → Bool :=
    fun c => match c with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
  let E8 : Finset (Bool × Bool × Bool × Bool) :=
    Finset.univ.filter (fun t => xor (xor t.1 t.2.1) (xor t.2.2.1 t.2.2.2) = false)
  let c0 : Bool := decide ((0 : ZMod 4) ∈ R)
  let c1 : Bool := decide ((1 : ZMod 4) ∈ R)
  let c2 : Bool := decide ((2 : ZMod 4) ∈ R)
  let c3 : Bool := decide ((3 : ZMod 4) ∈ R)
  have hcard : R.card = (if c0 then 1 else 0) + (if c1 then 1 else 0) +
      (if c2 then 1 else 0) + (if c3 then 1 else 0) := by
    have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have hsum : R.card = ∑ r ∈ (Finset.univ : Finset (ZMod 4)), if r ∈ R then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum, hu]
    have h01 : (0 : ZMod 4) ≠ 1 := by decide
    have h02 : (0 : ZMod 4) ≠ 2 := by decide
    have h03 : (0 : ZMod 4) ≠ 3 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    have h13 : (1 : ZMod 4) ≠ 3 := by decide
    have h23 : (2 : ZMod 4) ≠ 3 := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, c0, c1, c2, c3,
      decide_eq_true_eq]
    omega
  have hbij : (∑ b ∈ evenOri, if ∀ r ∈ R, b r = false then (1 : ZMod 2) else 0) =
      ∑ t ∈ E8, if (c0 = true → t.1 = false) ∧ (c1 = true → t.2.1 = false) ∧
          (c2 = true → t.2.2.1 = false) ∧ (c3 = true → t.2.2.2 = false)
        then (1 : ZMod 2) else 0 := by
    refine Finset.sum_bij' (fun b _ => (b 0, b 1, b 2, b 3))
      (fun t _ => oriOf4 t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun b hb => by simpa [E8, evenOri] using hb)
      (fun t ht => by simpa [E8, evenOri, oriOf4] using ht)
      (fun b _ => by funext c; fin_cases c <;> rfl)
      (fun t _ => by rcases t with ⟨a, b, c, d⟩; rfl)
      (fun b _ => by
        have hiff : (∀ r ∈ R, b r = false) ↔
            (c0 = true → b 0 = false) ∧ (c1 = true → b 1 = false) ∧
            (c2 = true → b 2 = false) ∧ (c3 = true → b 3 = false) := by
          simp only [c0, c1, c2, c3, decide_eq_true_eq]
          constructor
          · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
          · rintro ⟨h0, h1, h2, h3⟩ r hr
            fin_cases r
            · exact h0 hr
            · exact h1 hr
            · exact h2 hr
            · exact h3 hr
        simp only [hiff])
  rw [hbij, hcard]
  have hcheck : ∀ (m0 m1 m2 m3 : Bool),
      (∑ t ∈ E8, if (m0 = true → t.1 = false) ∧ (m1 = true → t.2.1 = false) ∧
          (m2 = true → t.2.2.1 = false) ∧ (m3 = true → t.2.2.2 = false)
        then (1 : ZMod 2) else 0) =
      if 3 ≤ (if m0 then 1 else 0) + (if m1 then 1 else 0) +
          (if m2 then 1 else 0) + (if m3 then 1 else 0)
      then 1 else 0 := by
    decide
  exact hcheck c0 c1 c2 c3

/-- Reusable modular rotation helpers on `Fin n` (`n ≥ 1`). -/
private lemma mod_add_sub_cancel {n : ℕ} (hn : 1 ≤ n) (i s : ℕ) (hi : i < n) :
    ((i + s) % n + (n - s % n)) % n = i := by
  rw [Nat.mod_add_mod, Nat.add_assoc]
  have h1 : s + (n - s % n) = n * (s / n + 1) := by
    have hdiv := Nat.div_add_mod s n
    have hlt := Nat.mod_lt s hn
    calc s + (n - s % n) = n * (s / n) + s % n + (n - s % n) := by rw [hdiv]
      _ = n * (s / n) + n := by omega
      _ = n * (s / n + 1) := by ring
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private lemma mod_sub_add_cancel {n : ℕ} (hn : 1 ≤ n) (i s : ℕ) (hi : i < n) :
    ((i + (n - s % n)) % n + s) % n = i := by
  rw [Nat.mod_add_mod, Nat.add_assoc]
  have h1 : (n - s % n) + s = n * (s / n + 1) := by
    have hdiv := Nat.div_add_mod s n
    have hlt := Nat.mod_lt s hn
    calc (n - s % n) + s = (n - s % n) + (n * (s / n) + s % n) := by rw [hdiv]
      _ = n * (s / n) + n := by omega
      _ = n * (s / n + 1) := by ring
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private lemma mod_rev_shift {n : ℕ} (hn : 1 ≤ n) (i s : ℕ) (hi : i < n) :
    (n - (i + s) % n) % n = ((n - i) % n + (n - s % n)) % n := by
  have hlt_is := Nat.mod_lt (i + s) hn
  have hlt_s := Nat.mod_lt s hn
  have hdiv_is := Nat.div_add_mod (i + s) n
  have hdiv_s := Nat.div_add_mod s n
  by_cases hi0 : i = 0
  · subst hi0; simp only [zero_add, Nat.sub_zero, Nat.mod_self]
  · have hlt_ni : n - i < n := by omega
    rw [Nat.mod_eq_of_lt hlt_ni]
    -- Both sides have the same sum with `(i + s) % n` modulo `n`!
    by_cases hsum_lt : i + s % n < n
    · have his : (i + s) % n = i + s % n := by
        rw [← Nat.add_mod_mod, Nat.mod_eq_of_lt hsum_lt]
      have hlt_sub : n - (i + s % n) < n := by omega
      rw [his, Nat.mod_eq_of_lt hlt_sub]
      have heq : n - i + (n - s % n) = (n - (i + s % n)) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub]
    · have his : (i + s) % n = i + s % n - n := by
        have h1 : i + s = (i + s % n - n) + n * (s / n + 1) := by
          calc i + s = i + (n * (s / n) + s % n) := by rw [hdiv_s]
            _ = (i + s % n - n) + (n * (s / n) + n) := by omega
            _ = (i + s % n - n) + n * (s / n + 1) := by ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [his]
      by_cases h0 : i + s % n = n
      · rw [h0, Nat.sub_self, Nat.sub_zero, Nat.mod_self]
        have : n - i + (n - s % n) = n := by omega
        rw [this, Nat.mod_self]
      · have hlt1 : n - (i + s % n - n) < n := by omega
        have heq : n - i + (n - s % n) = n - (i + s % n - n) := by omega
        rw [heq, Nat.mod_eq_of_lt hlt1]

/-- Cyclic rotation permutation on `Fin n`: `i ↦ (i + s) % n`. -/
private def rotFin {n : ℕ} (hn : 1 ≤ n) (s : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + s) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + (n - s % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext (mod_add_sub_cancel hn i.1 s i.2)
  right_inv i := Fin.ext (mod_sub_add_cancel hn i.1 s i.2)

/-- Cyclic shift of a Hamiltonian cycle preserves `∑ b ∈ evenOri, hamCycMatch hk T q b`. -/
private lemma hamCycSum_shift {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k)))
    (q : Equiv.Perm (Fin (4 * k))) (s : ℕ) :
    (∑ b ∈ evenOri, hamCycMatch hk T ((rotFin (by omega) s).trans q) b) =
    ∑ b ∈ evenOri, hamCycMatch hk T q b := by
  let rot := rotFin (by omega : 1 ≤ 4 * k) s
  have hshift_even : ∀ b ∈ evenOri, d4Ori (false, (s : ZMod 4)) b ∈ evenOri := fun b hb => by
    have hz : ∀ sh : ZMod 4, ∀ b0 b1 b2 b3 : Bool,
        xor (xor b0 b1) (xor b2 b3) = false →
        let f : ZMod 4 → Bool := fun c => match c with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
        xor (xor (d4Ori (false, sh) f 0) (d4Ori (false, sh) f 1))
            (xor (d4Ori (false, sh) f 2) (d4Ori (false, sh) f 3)) = false := by decide
    have hb' : xor (xor (b 0) (b 1)) (xor (b 2) (b 3)) = false := (Finset.mem_filter.mp hb).2
    have hfeq : (fun c : ZMod 4 => match c with | 0 => b 0 | 1 => b 1 | 2 => b 2 | 3 => b 3) = b := by
      funext c; fin_cases c <;> rfl
    simp only [evenOri, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [hfeq] using hz (s : ZMod 4) (b 0) (b 1) (b 2) (b 3) hb'
  have hshift_even' : ∀ b ∈ evenOri, d4Ori (false, -(s : ZMod 4)) b ∈ evenOri := fun b hb => by
    have hz : ∀ sh : ZMod 4, ∀ b0 b1 b2 b3 : Bool,
        xor (xor b0 b1) (xor b2 b3) = false →
        let f : ZMod 4 → Bool := fun c => match c with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
        xor (xor (d4Ori (false, sh) f 0) (d4Ori (false, sh) f 1))
            (xor (d4Ori (false, sh) f 2) (d4Ori (false, sh) f 3)) = false := by decide
    have hb' : xor (xor (b 0) (b 1)) (xor (b 2) (b 3)) = false := (Finset.mem_filter.mp hb).2
    have hfeq : (fun c : ZMod 4 => match c with | 0 => b 0 | 1 => b 1 | 2 => b 2 | 3 => b 3) = b := by
      funext c; fin_cases c <;> rfl
    simp only [evenOri, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [hfeq] using hz (-(s : ZMod 4)) (b 0) (b 1) (b 2) (b 3) hb'
  refine Finset.sum_bij' (fun b _ => d4Ori (false, (s : ZMod 4)) b)
    (fun b _ => d4Ori (false, -(s : ZMod 4)) b)
    (fun b hb => hshift_even b hb)
    (fun b hb => hshift_even' b hb)
    (fun b _ => by funext c; simp [d4Ori])
    (fun b _ => by funext c; simp [d4Ori])
    (fun b _ => ?_)
  unfold hamCycMatch
  refine Fintype.prod_equiv rot _ _ (fun i => ?_)
  have h1 : (rot.trans q) i = q (rot i) := rfl
  have h2 : (rot.trans q) ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ =
      q ⟨((rot i).1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ := by
    rw [Equiv.trans_apply]; congr 1; ext; simp only [rot, rotFin, Equiv.coe_fn_mk]
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  have hc : ((rot i).1 : ZMod 4) - (s : ZMod 4) = (i.1 : ZMod 4) := by
    simp only [rot, rotFin, Equiv.coe_fn_mk]
    have hdiv := (Nat.div_add_mod (i.1 + s) (4 * k)).symm
    have hcast : (((i.1 + s : ℕ) : ZMod 4)) = ((4 * k * ((i.1 + s) / (4 * k)) + (i.1 + s) % (4 * k) : ℕ) : ZMod 4) := by
      rw [← hdiv]
    have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
    simp only [Nat.cast_add, Nat.cast_mul, h4, zero_mul, zero_add] at hcast
    linear_combination -hcast
  rw [h1, h2]
  simp only [d4Ori, Bool.false_eq_true, ↓reduceIte, hc]

/-- Slice a length-`n` list `[p 0, ..., p (n-1)]` into nonempty contiguous segments at the gap
positions `j ∉ S` (`S : Finset (Fin (n - 1))`). -/
private def sliceAtGaps {α : Type*} {n : ℕ} (p : Fin n → α) (S : Finset (Fin (n - 1))) :
    List (List α) :=
  let rec go (i : ℕ) (cur : List α) : List (List α) :=
    if h : i < n then
      let cur' := cur ++ [p ⟨i, h⟩]
      if h1 : i + 1 < n then
        if (⟨i, by omega⟩ : Fin (n - 1)) ∈ S then
          go (i + 1) cur'
        else
          cur' :: go (i + 1) []
      else
        [cur']
    else
      []
  termination_by n - i
  go 0 []

private lemma sliceAtGaps_go_props {α : Type*} {n : ℕ} (p : Fin n → α) (S : Finset (Fin (n - 1))) :
    ∀ (m : ℕ) (i : ℕ) (cur : List α), n - i = m → i < n →
      let res := sliceAtGaps.go p S i cur
      res.flatten = cur ++ ((List.finRange n).drop i).map p ∧
      (∀ seg ∈ res, seg ≠ []) ∧
      (∀ (j : ℕ) (hj : j + 1 < n), i ≤ j →
        ((⟨j, by omega⟩ : Fin (n - 1)) ∉ S ↔
          ∃ r < res.length - 1,
            cur.length + (j - i) + 1 = ((res.take (r + 1)).map List.length).sum)) := by
  intro m
  induction m with
  | zero => intro i _ hm hi; omega
  | succ m ih =>
    intro i cur hm hi
    have heq_go : sliceAtGaps.go p S i cur =
        if h1 : i + 1 < n then
          if (⟨i, by omega⟩ : Fin (n - 1)) ∈ S then
            sliceAtGaps.go p S (i + 1) (cur ++ [p ⟨i, hi⟩])
          else
            (cur ++ [p ⟨i, hi⟩]) :: sliceAtGaps.go p S (i + 1) []
        else
          [cur ++ [p ⟨i, hi⟩]] := by
      conv_lhs => unfold sliceAtGaps.go
      rw [dif_pos hi]
    dsimp only
    rw [heq_go]
    by_cases h1 : i + 1 < n
    · rw [dif_pos h1]
      have hdrop : ((List.finRange n).drop i).map p = p ⟨i, hi⟩ :: ((List.finRange n).drop (i + 1)).map p := by
        have hd : (List.finRange n).drop i = ⟨i, hi⟩ :: (List.finRange n).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hi])]; simp
        rw [hd, List.map_cons]
      by_cases hS : (⟨i, by omega⟩ : Fin (n - 1)) ∈ S
      · rw [if_pos hS]
        have hrec := ih (i + 1) (cur ++ [p ⟨i, hi⟩]) (by omega) h1
        refine ⟨?_, hrec.2.1, ?_⟩
        · rw [hrec.1, hdrop, List.append_assoc, List.singleton_append]
        · intro j hj hij
          by_cases hji : j = i
          · subst hji
            constructor
            · intro hnot; exact absurd hS hnot
            · rintro ⟨r, hr, hlen⟩
              have hgt : cur.length + 1 < (((sliceAtGaps.go p S (j + 1) (cur ++ [p ⟨j, hi⟩])).take (r + 1)).map List.length).sum := by
                have hfirst : ∀ (k : ℕ) (a : ℕ) (c : List α), n - a = k → a < n →
                    match sliceAtGaps.go p S a c with
                    | [] => False
                    | hd :: _ => c.length < hd.length := by
                  intro k; induction k with
                  | zero => intro a _ hk ha; omega
                  | succ k ihk =>
                    intro a c hk ha
                    unfold sliceAtGaps.go; rw [dif_pos ha]
                    split_ifs with ha1 haS
                    · have hsub := ihk (a + 1) (c ++ [p ⟨a, ha⟩]) (by omega) ha1
                      cases hres : sliceAtGaps.go p S (a + 1) (c ++ [p ⟨a, ha⟩]) with
                      | nil => rw [hres] at hsub; exact hsub
                      | cons hd tl =>
                        rw [hres] at hsub; simp only [List.length_append, List.length_singleton] at hsub; omega
                    · simp
                    · simp
                have hf := hfirst (n - (j + 1)) (j + 1) (cur ++ [p ⟨j, hi⟩]) (by omega) h1
                cases hres : sliceAtGaps.go p S (j + 1) (cur ++ [p ⟨j, hi⟩]) with
                | nil => rw [hres] at hf; exact False.elim hf
                | cons hd tl =>
                  rw [hres] at hf
                  simp only [List.length_append, List.length_singleton] at hf
                  simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
                  omega
              omega
          · have hij' : i + 1 ≤ j := by omega
            have hiff := hrec.2.2 j hj hij'
            rw [hiff]
            have harith : (cur ++ [p ⟨i, hi⟩]).length + (j - (i + 1)) + 1 = cur.length + (j - i) + 1 := by
              simp only [List.length_append, List.length_singleton]; omega
            rw [harith]
      · rw [if_neg hS]
        have hrec := ih (i + 1) [] (by omega) h1
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.flatten_cons, hrec.1, List.nil_append, hdrop, List.append_assoc, List.singleton_append]
        · intro seg hseg
          rcases List.mem_cons.mp hseg with rfl | htl
          · simp
          · exact hrec.2.1 seg htl
        · intro j hj hij
          by_cases hji : j = i
          · subst hji
            constructor
            · intro _
              have hne_go : 1 ≤ (sliceAtGaps.go p S (j + 1) []).length := by
                have hfl := hrec.1
                cases hres : sliceAtGaps.go p S (j + 1) [] with
                | nil =>
                  rw [hres, List.flatten_nil, List.nil_append] at hfl
                  have := congrArg List.length hfl
                  simp only [List.length_nil, List.length_map, List.length_drop, List.length_finRange] at this
                  omega
                | cons _ _ => simp
              refine ⟨0, by simp; omega, ?_⟩
              simp
            · intro _; exact hS
          · have hij' : i + 1 ≤ j := by omega
            have hiff := hrec.2.2 j hj hij'
            rw [hiff]
            constructor
            · rintro ⟨r, hr, hlen⟩
              refine ⟨r + 1, by simp; omega, ?_⟩
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_append,
                List.length_singleton, List.length_nil, zero_add] at hlen ⊢
              omega
            · rintro ⟨r, hr, hlen⟩
              cases r with
              | zero =>
                simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero, List.length_append, List.length_singleton] at hlen
                omega
              | succ r' =>
                refine ⟨r', by simp at hr; omega, ?_⟩
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_append,
                  List.length_singleton, List.length_nil, zero_add] at hlen ⊢
                omega
    · rw [dif_neg h1]
      have hdrop : ((List.finRange n).drop i).map p = [p ⟨i, hi⟩] := by
        have hi_eq : i = n - 1 := by omega
        have hd : (List.finRange n).drop i = [⟨i, hi⟩] := by
          rw [List.drop_eq_getElem_cons (by simp; exact hi)]
          simp only [List.getElem_finRange, Fin.cast_mk]
          have hnil : (List.finRange n).drop (i + 1) = [] := by
            rw [List.drop_eq_nil_iff]; simp; omega
          rw [hnil]
        rw [hd]; rfl
      refine ⟨by simp [hdrop], ?_, ?_⟩
      · intro seg hseg; rw [List.mem_singleton.mp hseg]; simp
      · intro j hj hij; omega

/-- Product of `T.adj` along adjacent pairs of a list `seg`. -/
private def segWeight {n : ℕ} (T : Tournament (Fin n)) : List (Fin n) → ZMod 2
  | [] => 1
  | [_] => 1
  | x :: y :: rest => T.adj x y * segWeight T (y :: rest)

private lemma segWeight_append_gap {n : ℕ} (T : Tournament (Fin n))
    (segs : List (List (Fin n))) (p : Fin n → Fin n) (S : Finset (Fin (n - 1)))
    (hn : 1 ≤ n)
    (hflat : segs.flatten = (List.finRange n).map p)
    (hnonempty : ∀ seg ∈ segs, seg ≠ [])
    (hgaps : ∀ (j : ℕ) (hj : j + 1 < n),
      ((⟨j, by omega⟩ : Fin (n - 1)) ∉ S ↔
        ∃ r < segs.length - 1, j + 1 = ((segs.take (r + 1)).map List.length).sum)) :
    (∏ j ∈ S, T.adj (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) =
    (segs.map (segWeight T)).prod := by
  -- Prove by general list lemma: `(segs.map (segWeight T)).prod = ∏ j ∈ non-boundary indices, T.adj (flat[j]) (flat[j+1])`!
  have hlist : ∀ (L : List (List (Fin n))), (∀ s ∈ L, s ≠ []) →
      (L.map (segWeight T)).prod =
        ∏ j ∈ (Finset.range (L.flatten.length - 1)).filter (fun j =>
            ¬ ∃ r < L.length - 1, j + 1 = ((L.take (r + 1)).map List.length).sum),
          if h : j + 1 < L.flatten.length then
            T.adj (L.flatten[j]'(by omega)) (L.flatten[j + 1]'h)
          else 1 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons seg tl ih =>
      intro hne
      have hseg_ne : seg ≠ [] := hne seg List.mem_cons_self
      have htl_ne : ∀ s ∈ tl, s ≠ [] := fun s hs => hne s (List.mem_cons_of_mem _ hs)
      have hseg_pos : 1 ≤ seg.length := List.length_pos_of_ne_nil hseg_ne
      simp only [List.map_cons, List.prod_cons, ih htl_ne]
      -- Compute `segWeight T seg` as product over `j < seg.length - 1`
      have hseg_prod : ∀ (l : List (Fin n)),
          segWeight T l = ∏ j ∈ Finset.range (l.length - 1),
            if h : j + 1 < l.length then T.adj (l[j]'(by omega)) (l[j + 1]'h) else 1 := by
        intro l; induction l with
        | nil => simp [segWeight]
        | cons x rest ihr =>
          cases rest with
          | nil => simp [segWeight]
          | cons y rest' =>
            simp only [segWeight, ihr, List.length_cons, Nat.add_sub_cancel]
            rw [Finset.prod_range_succ']
            simp only [Nat.zero_add, Nat.lt_add_left_iff_pos, Nat.succ_pos', ↓reduceDIte,
              List.getElem_cons_zero, List.getElem_cons_succ, mul_comm]
            congr 1
            refine Finset.prod_congr rfl (fun j hj => ?_)
            have hlt : j + 1 < rest'.length + 1 := by have := Finset.mem_range.mp hj; omega
            have hlt2 : j + 1 + 1 < rest'.length + 1 + 1 := by omega
            simp only [hlt, hlt2, ↓reduceDIte]
      rw [hseg_prod seg]
      cases tl with
      | nil =>
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_nil,
          Nat.zero_sub, Finset.range_zero, Finset.prod_empty, mul_one,
          List.length_singleton, Nat.sub_self, Nat.not_lt_zero, false_and, exists_false,
          not_false_eq_true, Finset.filter_true]
      | cons seg2 tl' =>
        set tl := seg2 :: tl'
        have htl_pos : 1 ≤ tl.flatten.length := by
          have : seg2 ≠ [] := htl_ne seg2 List.mem_cons_self
          have := List.length_pos_of_ne_nil this
          simp [tl]; omega
        -- Split the RHS filtered range into `j < seg.length - 1` and `j ≥ seg.length`!
        let fAll (j : ℕ) : ZMod 2 :=
          if h : j + 1 < (seg ++ tl.flatten).length then
            T.adj ((seg ++ tl.flatten)[j]'(by omega)) ((seg ++ tl.flatten)[j + 1]'h)
          else 1
        let A : Finset ℕ := Finset.range (seg.length - 1)
        let B : Finset ℕ := ((Finset.range (tl.flatten.length - 1)).filter (fun j =>
            ¬ ∃ r < tl.length - 1, j + 1 = ((tl.take (r + 1)).map List.length).sum)).image (· + seg.length)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro j h1 h2
          rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
          have := Finset.mem_range.mp h1; omega
        have hun : A ∪ B = (Finset.range ((seg :: tl).flatten.length - 1)).filter (fun j =>
            ¬ ∃ r < (seg :: tl).length - 1, j + 1 = (((seg :: tl).take (r + 1)).map List.length).sum) := by
          ext j
          simp only [A, B, Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_filter,
            List.flatten_cons, List.length_append, List.length_cons, Nat.add_sub_cancel]
          constructor
          · rintro (hj | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
            · refine ⟨by omega, ?_⟩
              rintro ⟨r, _, hsum⟩
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hsum
              omega
            · refine ⟨by omega, ?_⟩
              rintro ⟨r, hr, hsum⟩
              cases r with
              | zero => simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero] at hsum; omega
              | succ r' =>
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hsum
                exact hk2 ⟨r', by omega, by omega⟩
          · rintro ⟨hj, hno⟩
            by_cases hlt : j < seg.length - 1
            · exact Or.inl hlt
            · by_cases heq : j = seg.length - 1
              · exfalso
                apply hno
                refine ⟨0, by simp [tl], ?_⟩
                simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero]; omega
              · right
                refine ⟨j - seg.length, ⟨by omega, ?_⟩, by omega⟩
                rintro ⟨r', hr', hsum'⟩
                apply hno
                refine ⟨r' + 1, by omega, ?_⟩
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
        rw [← hun]
        change (∏ j ∈ A, if h : j + 1 < seg.length then T.adj (seg[j]'(by omega)) (seg[j + 1]'h) else 1) *
            (∏ j ∈ (Finset.range (tl.flatten.length - 1)).filter (fun j =>
              ¬ ∃ r < tl.length - 1, j + 1 = ((tl.take (r + 1)).map List.length).sum),
              if h : j + 1 < tl.flatten.length then T.adj (tl.flatten[j]'(by omega)) (tl.flatten[j + 1]'h) else 1) =
          ∏ j ∈ A ∪ B, fAll j
        rw [Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_congr rfl (fun j hj => ?_)
          have hlt : j + 1 < seg.length := by have := Finset.mem_range.mp hj; omega
          have hlt2 : j + 1 < (seg ++ tl.flatten).length := by simp; omega
          simp only [fAll, hlt, hlt2, ↓reduceDIte, List.getElem_append_left (by omega : j < seg.length),
            List.getElem_append_left hlt]
        · rw [Finset.prod_image (fun x _ y _ h => by omega)]
          refine Finset.prod_congr rfl (fun j hj => ?_)
          have hlt : j + 1 < tl.flatten.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
          have hlt2 : (j + seg.length) + 1 < (seg ++ tl.flatten).length := by rw [List.length_append]; omega
          simp only [fAll, hlt, hlt2, ↓reduceDIte]
          have ha1 : (seg ++ tl.flatten)[j + seg.length]'(by rw [List.length_append]; omega) = tl.flatten[j]'(by omega) := by
            have hge : seg.length ≤ j + seg.length := by omega
            rw [List.getElem_append_right hge]; congr 1; omega
          have ha2 : (seg ++ tl.flatten)[j + seg.length + 1]'hlt2 = tl.flatten[j + 1]'hlt := by
            have hge : seg.length ≤ j + seg.length + 1 := by omega
            rw [List.getElem_append_right hge]; congr 1; omega
          rw [ha1, ha2]
  rw [hlist segs hnonempty]
  have hlen : segs.flatten.length = n := by rw [hflat]; simp
  refine Finset.prod_bij (fun j _ => j.1)
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_range, hlen]
      refine ⟨j.2, ?_⟩
      intro hex
      exact (hgaps j.1 (by omega)).mpr hex hj)
    (fun j₁ _ j₂ _ h => Fin.ext h)
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_range, hlen] at hj
      refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
      by_contra hnot
      exact hj.2 ((hgaps j (by omega)).mp hnot))
    (fun j _ => by
      have hlt : j.1 + 1 < segs.flatten.length := by omega
      simp only [hlt, ↓reduceDIte]
      have hg1 : segs.flatten[j.1]'(by omega) = p ⟨j.1, by omega⟩ := by
        simp [hflat]
      have hg2 : segs.flatten[j.1 + 1]'hlt = p ⟨j.1 + 1, by omega⟩ := by
        simp [hflat]
      rw [hg1, hg2])

/-- **Link 4a (Single-Arc-Flip Invariance of `H_std`):**
Reversing any single arc `{a, b}` of a `4k`-vertex tournament preserves `H_std hk T`. -/
theorem Hstd_flip_arc {k : ℕ} (hk : 1 ≤ k) (T T' : Tournament (Fin (4 * k)))
    (a b : Fin (4 * k)) (hab : a ≠ b)
    (hother : ∀ u v : Fin (4 * k), (u ≠ a ∨ v ≠ b) → (u ≠ b ∨ v ≠ a) → T'.adj u v = T.adj u v)
    (hflip : T'.adj a b = T.adj a b + 1) :
    H_std hk T' = H_std hk T := by
  have hflip_ba : T'.adj b a = T.adj b a + 1 := by
    have h1 := T.complete a b hab
    have h2 := T'.complete a b hab
    rw [hflip] at h2
    have h2z : (1 : ZMod 2) + 1 = 0 := by decide
    linear_combination h2 - h1 - h2z
  have hdiff_arc : ∀ (x : Bool), arcDir T' x a b + arcDir T x a b = 1 := fun x => by
    cases x
    · simp only [arcDir, Bool.false_eq_true, ↓reduceIte, hflip_ba]
      have h2 := zmod2_add_self' (T.adj b a)
      linear_combination h2
    · simp only [arcDir, ↓reduceIte, hflip]
      have h2 := zmod2_add_self' (T.adj a b)
      linear_combination h2
  -- Show `H_std hk T' + H_std hk T = 0`!
  suffices hzero : H_std hk T' + H_std hk T = 0 by
    have h2 : H_std hk T + H_std hk T = 0 := zmod2_add_self' _
    linear_combination hzero - h2
  -- Step 1: Identify `H_std hk T' + H_std hk T` with the sum over Hamiltonian paths `b ⇝ a`!
  let pathsBA : Finset (Equiv.Perm (Fin (4 * k))) :=
    Finset.univ.filter (fun p => p ⟨0, by omega⟩ = b ∧ p ⟨4 * k - 1, by omega⟩ = a)
  let usesAB (q : Equiv.Perm (Fin (4 * k))) : Prop :=
    ∃ i : Fin (4 * k),
      (q i = a ∧ q ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ = b) ∨
      (q i = b ∧ q ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ = a)
  have : DecidablePred usesAB := fun q => by unfold usesAB; infer_instance
  have hstep1 : H_std hk T' + H_std hk T =
      ∑ p ∈ pathsBA, ∑ bOri ∈ evenOri,
        ∏ j : Fin (4 * k - 1), arcDir T (bOri (j.1 : ZMod 4)) (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) := by
    unfold H_std
    rw [← Finset.sum_add_distrib]
    -- Split `canHamCyc hk` into `usesAB` vs `¬ usesAB`
    have hcancel_no : ∀ q ∈ canHamCyc hk, ¬ usesAB q →
        (∑ bOri ∈ evenOri, hamCycMatch hk T' q bOri) + (∑ bOri ∈ evenOri, hamCycMatch hk T q bOri) = 0 := by
      intro q _ hno
      have heq : (∑ bOri ∈ evenOri, hamCycMatch hk T' q bOri) = ∑ bOri ∈ evenOri, hamCycMatch hk T q bOri := by
        refine Finset.sum_congr rfl (fun bOri _ => Finset.prod_congr rfl (fun i _ => ?_))
        have hni : ¬ ((q i = a ∧ q ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ = b) ∨
            (q i = b ∧ q ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ = a)) := fun h => hno ⟨i, h⟩
        cases bOri (i.1 : ZMod 4)
        · exact hother _ _ (by tauto) (by tauto)
        · exact hother _ _ (by tauto) (by tauto)
      rw [heq, zmod2_add_self']
    rw [← Finset.sum_filter_of_ne (p := usesAB) (fun q hq hne => by by_contra hno; exact hne (hcancel_no q hq hno))]
    -- Helper: for any `p ∈ pathsBA`, there is a UNIQUE `q ∈ (canHamCyc hk).filter usesAB`
    -- realizing the same undirected cycle! Specifically, rotate `p` so `0` is at index `0`, then
    -- reverse if needed so `q 1 < q (4*k - 1)`.
    let rotBy (s : ℕ) : Equiv.Perm (Fin (4 * k)) := rotFin (by omega) s
    let toCan (p : Equiv.Perm (Fin (4 * k))) : Equiv.Perm (Fin (4 * k)) :=
      let q0 := (rotBy (p.symm ⟨0, by omega⟩).1).trans p
      if q0 ∈ canHamCyc hk then q0 else (revPermFin (by omega)).trans q0
    let fromCan (q : Equiv.Perm (Fin (4 * k))) : Equiv.Perm (Fin (4 * k)) :=
      let q' := (rotBy (q.symm b).1).trans q
      if q' ⟨4 * k - 1, by omega⟩ = a then q'
      else (revPermFin (by omega)).trans q'
    have htoCan_sum : ∀ (TT : Tournament (Fin (4 * k))) (p : Equiv.Perm (Fin (4 * k))),
        (∑ bOri ∈ evenOri, hamCycMatch hk TT (toCan p) bOri) =
        ∑ bOri ∈ evenOri, hamCycMatch hk TT p bOri := fun TT p => by
      dsimp only [toCan]
      split_ifs
      · exact hamCycSum_shift hk TT p (p.symm ⟨0, by omega⟩).1
      · rw [hamCycSum_rev hk TT, hamCycSum_shift hk TT p (p.symm ⟨0, by omega⟩).1]
    have hp_diff : ∀ p ∈ pathsBA,
        (∑ bOri ∈ evenOri, hamCycMatch hk T' p bOri) + (∑ bOri ∈ evenOri, hamCycMatch hk T p bOri) =
        ∑ bOri ∈ evenOri, ∏ j : Fin (4 * k - 1),
          arcDir T (bOri (j.1 : ZMod 4)) (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) := fun p hp => by
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp0, hplast⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun bOri _ => ?_)
      unfold hamCycMatch
      let lastIdx : Fin (4 * k) := ⟨4 * k - 1, by omega⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ lastIdx),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ lastIdx)]
      have hrest : ∀ (TT : Tournament (Fin (4 * k))),
          (∀ u v, (u ≠ a ∨ v ≠ b) → (u ≠ b ∨ v ≠ a) → TT.adj u v = T.adj u v) →
          (∏ i ∈ Finset.univ.erase lastIdx,
            arcDir TT (bOri (i.1 : ZMod 4)) (p i) (p ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩)) =
          ∏ j : Fin (4 * k - 1), arcDir T (bOri (j.1 : ZMod 4)) (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) := by
        intro TT hTT
        refine Finset.prod_bij (fun i hi => ⟨i.1, by
            have hne : i ≠ lastIdx := Finset.ne_of_mem_erase hi
            have : i.1 ≠ 4 * k - 1 := fun h => hne (Fin.ext h); omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin (4 * k - 1) => x.1) h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by
            have hne : i ≠ lastIdx := Finset.ne_of_mem_erase hi
            have hlt : i.1 + 1 < 4 * k := by have : i.1 ≠ 4 * k - 1 := fun h => hne (Fin.ext h); omega
            have hnext : (⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = ⟨i.1 + 1, hlt⟩ := by
              ext; exact Nat.mod_eq_of_lt hlt
            rw [hnext]
            have hne_a : p i ≠ a := fun h => hne (p.injective (h.trans hplast.symm))
            have hne_b : p ⟨i.1 + 1, hlt⟩ ≠ b := fun h => by
              have := congrArg Fin.val (p.injective (h.trans hp0.symm)); dsimp only at this; omega
            have hnot_ba : ¬ (p i = b ∧ p ⟨i.1 + 1, hlt⟩ = a) := fun ⟨h1, h2⟩ => by
              have h0 := congrArg Fin.val (p.injective (h1.trans hp0.symm))
              have hlast := congrArg Fin.val (p.injective (h2.trans hplast.symm))
              dsimp only at h0 hlast; omega
            have hi_eq : (⟨i.1, by omega⟩ : Fin (4 * k)) = i := Fin.ext rfl
            rw [hi_eq]
            cases bOri (i.1 : ZMod 4)
            · exact hTT _ _ (by tauto) (by tauto)
            · exact hTT _ _ (by tauto) (by tauto))
      rw [hrest T' hother, hrest T (fun _ _ _ _ => rfl), ← add_mul]
      have hnext_last : (⟨(lastIdx.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = ⟨0, by omega⟩ := by
        ext; dsimp only [lastIdx]
        have h4k : 4 * k - 1 + 1 = 4 * k := by omega
        rw [h4k, Nat.mod_self]
      rw [hnext_last, hplast, hp0, hdiff_arc, one_mul]
    have hrev0 : revPermFin (n := 4 * k) (by omega) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp only [revPermFin, Equiv.coe_fn_mk, Nat.sub_zero, Nat.mod_self]
    have hrev1 : revPermFin (n := 4 * k) (by omega) ⟨1, by omega⟩ = ⟨4 * k - 1, by omega⟩ := by
      ext; simp only [revPermFin, Equiv.coe_fn_mk]; exact Nat.mod_eq_of_lt (by omega)
    have hrevLast : revPermFin (n := 4 * k) (by omega) ⟨4 * k - 1, by omega⟩ = ⟨1, by omega⟩ := by
      ext; simp only [revPermFin, Equiv.coe_fn_mk]
      have h4k : 4 * k - (4 * k - 1) = 1 := by omega
      rw [h4k, Nat.mod_eq_of_lt (by omega)]
    have hrot_trans : ∀ (s₁ s₂ : ℕ), (rotBy s₁).trans (rotBy s₂) = rotBy (s₁ + s₂) := fun s₁ s₂ => by
      apply Equiv.ext; intro i; ext; simp only [Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hrot_rev : ∀ (s : ℕ), (rotBy s).trans (revPermFin (by omega)) =
        (revPermFin (by omega)).trans (rotBy (4 * k - s % (4 * k))) := fun s => by
      apply Equiv.ext; intro i; ext; simp only [Equiv.trans_apply, rotBy, rotFin, revPermFin, Equiv.coe_fn_mk]
      exact mod_rev_shift (by omega) i.1 s i.2
    have hrot_cancel : ∀ (s : ℕ), (rotBy ((4 * k - s % (4 * k)) % (4 * k))).trans (rotBy s) = Equiv.refl _ := fun s => by
      apply Equiv.ext; intro i; ext; simp only [Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, Equiv.refl_apply]
      rw [Nat.add_mod_mod]
      exact mod_sub_add_cancel (by omega) i.1 s i.2
    symm
    refine Finset.sum_bij' (fun p _ => toCan p) (fun q _ => fromCan q) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp0, hplast⟩
      let q0 := (rotBy (p.symm ⟨0, by omega⟩).1).trans p
      have hq0_zero : q0 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        simp only [q0, Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, zero_add]
        have hm : (⟨(p.symm ⟨0, by omega⟩).1 % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = p.symm ⟨0, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (p.symm ⟨0, by omega⟩).2)
        rw [hm, Equiv.apply_symm_apply]
      have hq0_can_or_rev : toCan p ∈ canHamCyc hk := by
        dsimp only [toCan]
        by_cases h : q0 ∈ canHamCyc hk
        · rw [if_pos h]; exact h
        · rw [if_neg h]
          have h1 : (revPermFin (by omega) |>.trans q0) ⟨1, by omega⟩ = q0 ⟨4 * k - 1, by omega⟩ := by
            rw [Equiv.trans_apply, hrev1]
          have h2 : (revPermFin (by omega) |>.trans q0) ⟨4 * k - 1, by omega⟩ = q0 ⟨1, by omega⟩ := by
            rw [Equiv.trans_apply, hrevLast]
          have hne : q0 ⟨1, by omega⟩ ≠ q0 ⟨4 * k - 1, by omega⟩ := fun heq => by
            have := congrArg Fin.val (q0.injective heq); dsimp only at this; omega
          simp only [canHamCyc, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          refine ⟨by rw [Equiv.trans_apply, hrev0, hq0_zero], ?_⟩
          rw [h1, h2]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd ⟨hq0_zero, hlt⟩ h
          · exact hgt
      have huses : usesAB (toCan p) := by
        have hq0_uses : ∃ i : Fin (4 * k),
            q0 i = a ∧ q0 ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ = b := by
          refine ⟨(rotBy (p.symm ⟨0, by omega⟩).1).symm ⟨4 * k - 1, by omega⟩, ?_, ?_⟩
          · simp [q0, hplast]
          · simp only [q0, Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
            have hmod : (((4 * k - 1 + (4 * k - (p.symm ⟨0, by omega⟩).1 % (4 * k))) % (4 * k) + 1) % (4 * k) +
                (p.symm ⟨0, by omega⟩).1) % (4 * k) = 0 := by
              rw [Nat.mod_eq_of_lt (p.symm ⟨0, by omega⟩).2, Nat.mod_add_mod, Nat.add_assoc _ 1, Nat.mod_add_mod]
              have hsum : 4 * k - 1 + (4 * k - (p.symm ⟨0, by omega⟩).1) + (1 + (p.symm ⟨0, by omega⟩).1) = 4 * k * 2 := by
                have := (p.symm ⟨0, by omega⟩).2; omega
              rw [hsum, Nat.mul_mod_right]
            have hidx : (⟨(((4 * k - 1 + (4 * k - (p.symm ⟨0, by omega⟩).1 % (4 * k))) % (4 * k) + 1) % (4 * k) +
                (p.symm ⟨0, by omega⟩).1) % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = ⟨0, by omega⟩ :=
              Fin.ext hmod
            rw [hidx, hp0]
        dsimp only [toCan]
        split_ifs
        · rcases hq0_uses with ⟨i, hi1, hi2⟩; exact ⟨i, Or.inl ⟨hi1, hi2⟩⟩
        · rcases hq0_uses with ⟨i, hi1, hi2⟩
          let j : Fin (4 * k) := ⟨(4 * k - 1 - i.1) % (4 * k), Nat.mod_lt _ (by omega)⟩
          refine ⟨j, Or.inr ⟨?_, ?_⟩⟩
          · rw [Equiv.trans_apply]; convert hi2 using 2; ext; simp only [revPermFin, j, Equiv.coe_fn_mk]
            have hlt : 4 * k - 1 - i.1 < 4 * k := by omega
            rw [Nat.mod_eq_of_lt hlt]
            by_cases hlt1 : i.1 + 1 < 4 * k
            · rw [Nat.mod_eq_of_lt hlt1]
              have hsub : 4 * k - (4 * k - 1 - i.1) = i.1 + 1 := by omega
              rw [hsub, Nat.mod_eq_of_lt hlt1]
            · have hi' : i.1 = 4 * k - 1 := by omega
              have h4k : 4 * k - 1 + 1 = 4 * k := by omega
              rw [hi', Nat.sub_self, Nat.sub_zero, Nat.mod_self, h4k, Nat.mod_self]
          · rw [Equiv.trans_apply]; convert hi1 using 2; ext; simp only [revPermFin, j, Equiv.coe_fn_mk]
            have hlt : 4 * k - 1 - i.1 < 4 * k := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have h1 : 4 * k - 1 - i.1 + 1 = 4 * k - i.1 := by omega
            rw [h1]
            by_cases hi0 : i.1 = 0
            · simp [hi0]
            · have hlt2 : 4 * k - i.1 < 4 * k := by omega
              rw [Nat.mod_eq_of_lt hlt2]
              have h2 : 4 * k - (4 * k - i.1) = i.1 := by omega
              rw [h2, Nat.mod_eq_of_lt i.2]
      exact Finset.mem_filter.mpr ⟨hq0_can_or_rev, huses⟩
    · intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨i, ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩⟩
      · let q' := (rotBy (q.symm b).1).trans q
        have hqb : q.symm b = ⟨(i.1 + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ := q.injective (by simp [hi2])
        have hq'0 : q' ⟨0, by omega⟩ = b := by
          simp only [q', Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, zero_add]
          have hm : (⟨(q.symm b).1 % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = q.symm b :=
            Fin.ext (Nat.mod_eq_of_lt (q.symm b).2)
          rw [hm, Equiv.apply_symm_apply]
        have hq'last : q' ⟨4 * k - 1, by omega⟩ = a := by
          simp only [q', Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, hqb]
          convert hi1 using 2; ext; dsimp only
          rw [Nat.add_mod_mod]
          have h4k : 4 * k - 1 + (i.1 + 1) = i.1 + 4 * k := by omega
          rw [h4k, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        simp only [pathsBA, Finset.mem_filter, Finset.mem_univ, true_and, fromCan]
        change (if q' ⟨4 * k - 1, by omega⟩ = a then q' else (revPermFin (by omega)).trans q') ⟨0, by omega⟩ = b ∧
          (if q' ⟨4 * k - 1, by omega⟩ = a then q' else (revPermFin (by omega)).trans q') ⟨4 * k - 1, by omega⟩ = a
        rw [if_pos hq'last]
        exact ⟨hq'0, hq'last⟩
      · let q' := (rotBy (q.symm b).1).trans q
        have hqb : q.symm b = i := q.injective (by simp [hi1])
        have hq'0 : q' ⟨0, by omega⟩ = b := by
          simp only [q', Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, zero_add]
          have hm : (⟨(q.symm b).1 % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = q.symm b :=
            Fin.ext (Nat.mod_eq_of_lt (q.symm b).2)
          rw [hm, Equiv.apply_symm_apply]
        have hq'1 : q' ⟨1, by omega⟩ = a := by
          simp only [q', Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, hqb]
          convert hi2 using 2; ext; dsimp only; rw [Nat.add_comm]
        have hne_last : q' ⟨4 * k - 1, by omega⟩ ≠ a := fun h => by
          have := congrArg Fin.val (q'.injective (h.trans hq'1.symm)); dsimp only at this; omega
        simp only [pathsBA, Finset.mem_filter, Finset.mem_univ, true_and, fromCan]
        change (if q' ⟨4 * k - 1, by omega⟩ = a then q' else (revPermFin (by omega)).trans q') ⟨0, by omega⟩ = b ∧
          (if q' ⟨4 * k - 1, by omega⟩ = a then q' else (revPermFin (by omega)).trans q') ⟨4 * k - 1, by omega⟩ = a
        rw [if_neg hne_last]
        refine ⟨by rw [Equiv.trans_apply, hrev0, hq'0], by rw [Equiv.trans_apply, hrevLast, hq'1]⟩
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp0, hplast⟩
      have hfrom_rot : ∀ s : ℕ, fromCan ((rotBy s).trans p) = p := fun s => by
        let q := (rotBy s).trans p
        have hqb : (q.symm b).1 = (4 * k - s % (4 * k)) % (4 * k) := by
          have h1 : q ⟨(4 * k - s % (4 * k)) % (4 * k), Nat.mod_lt _ (by omega)⟩ = b := by
            simp only [q, Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk]
            have hm : ((4 * k - s % (4 * k)) % (4 * k) + s) % (4 * k) = 0 := by
              have := mod_sub_add_cancel (by omega : 1 ≤ 4 * k) 0 s (by omega)
              simpa using this
            have hidx : (⟨((4 * k - s % (4 * k)) % (4 * k) + s) % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = ⟨0, by omega⟩ :=
              Fin.ext hm
            rw [hidx, hp0]
          exact congrArg Fin.val (q.injective ((Equiv.apply_symm_apply q b).trans h1.symm))
        have hq' : (rotBy (q.symm b).1).trans q = p := by
          dsimp only [q]; rw [← Equiv.trans_assoc, hqb, hrot_cancel s, Equiv.refl_trans]
        dsimp only [fromCan]
        change (if ((rotBy (q.symm b).1).trans q) ⟨4 * k - 1, by omega⟩ = a then (rotBy (q.symm b).1).trans q
          else (revPermFin (by omega)).trans ((rotBy (q.symm b).1).trans q)) = p
        rw [hq', hplast, if_pos rfl]
      have hfrom_rev : ∀ s : ℕ, fromCan ((revPermFin (by omega)).trans ((rotBy s).trans p)) = p := fun s => by
        let q := (revPermFin (by omega)).trans ((rotBy s).trans p)
        have hq' : (rotBy (q.symm b).1).trans q = (revPermFin (by omega)).trans p := by
          have hqb : (q.symm b).1 = s % (4 * k) := by
            have h1 : q ⟨s % (4 * k), Nat.mod_lt _ (by omega)⟩ = b := by
              simp only [q, Equiv.trans_apply, rotBy, rotFin, revPermFin, Equiv.coe_fn_mk]
              have hm : ((4 * k - s % (4 * k)) % (4 * k) + s) % (4 * k) = 0 := by
                have := mod_sub_add_cancel (by omega : 1 ≤ 4 * k) 0 s (by omega)
                simpa using this
              have hidx : (⟨((4 * k - s % (4 * k)) % (4 * k) + s) % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = ⟨0, by omega⟩ :=
                Fin.ext hm
              rw [hidx, hp0]
            exact congrArg Fin.val (q.injective ((Equiv.apply_symm_apply q b).trans h1.symm))
          dsimp only [q]; rw [← Equiv.trans_assoc, hrot_rev, Equiv.trans_assoc, hqb]
          have hms : (4 * k - (s % (4 * k)) % (4 * k)) = 4 * k - s % (4 * k) := by rw [Nat.mod_mod]
          rw [hms, ← Equiv.trans_assoc (rotBy _)]
          have hrc : (rotBy (4 * k - s % (4 * k))).trans (rotBy s) = Equiv.refl _ := by
            apply Equiv.ext; intro i; ext; simp only [Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, Equiv.refl_apply]
            exact mod_sub_add_cancel (by omega) i.1 s i.2
          rw [hrc, Equiv.refl_trans]
        have hne_last : ((revPermFin (by omega)).trans p) ⟨4 * k - 1, by omega⟩ ≠ a := by
          intro h
          rw [Equiv.trans_apply, hrevLast] at h
          have := congrArg Fin.val (p.injective (h.trans hplast.symm)); dsimp only at this; omega
        dsimp only [fromCan]
        change (if ((rotBy (q.symm b).1).trans q) ⟨4 * k - 1, by omega⟩ = a then (rotBy (q.symm b).1).trans q
          else (revPermFin (by omega)).trans ((rotBy (q.symm b).1).trans q)) = p
        rw [hq', if_neg hne_last]
        apply Equiv.ext; intro i; simp only [Equiv.trans_apply]
        congr 1; exact Equiv.symm_apply_apply (revPermFin (by omega)) i
      dsimp only [toCan]
      split_ifs
      · exact hfrom_rot _
      · exact hfrom_rev _
    · intro q hq
      have hcan := (Finset.mem_filter.mp hq).1
      rcases (Finset.mem_filter.mp hcan).2 with ⟨hq0, hq1lt⟩
      have hto_rot : ∀ s : ℕ, toCan ((rotBy s).trans q) = q := fun s => by
        let p := (rotBy s).trans q
        have hp0 : (p.symm ⟨0, by omega⟩).1 = (4 * k - s % (4 * k)) % (4 * k) := by
          have h1 : p ⟨(4 * k - s % (4 * k)) % (4 * k), Nat.mod_lt _ (by omega)⟩ = ⟨0, by omega⟩ := by
            simp only [p, Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk]
            have hm : ((4 * k - s % (4 * k)) % (4 * k) + s) % (4 * k) = 0 := by
              have := mod_sub_add_cancel (by omega : 1 ≤ 4 * k) 0 s (by omega)
              simpa using this
            have hidx : (⟨((4 * k - s % (4 * k)) % (4 * k) + s) % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = ⟨0, by omega⟩ :=
              Fin.ext hm
            rw [hidx, hq0]
          exact congrArg Fin.val (p.injective ((Equiv.apply_symm_apply p ⟨0, by omega⟩).trans h1.symm))
        have hq0_eq : (rotBy (p.symm ⟨0, by omega⟩).1).trans p = q := by
          dsimp only [p]; rw [← Equiv.trans_assoc, hp0, hrot_cancel s, Equiv.refl_trans]
        dsimp only [toCan]
        change (if (rotBy (p.symm ⟨0, by omega⟩).1).trans p ∈ canHamCyc hk
          then (rotBy (p.symm ⟨0, by omega⟩).1).trans p
          else (revPermFin (by omega)).trans ((rotBy (p.symm ⟨0, by omega⟩).1).trans p)) = q
        rw [hq0_eq, if_pos hcan]
      have hto_rev : ∀ s : ℕ, toCan ((revPermFin (by omega)).trans ((rotBy s).trans q)) = q := fun s => by
        let p := (revPermFin (by omega)).trans ((rotBy s).trans q)
        have hq0_eq : (rotBy (p.symm ⟨0, by omega⟩).1).trans p = (revPermFin (by omega)).trans q := by
          have hp0 : (p.symm ⟨0, by omega⟩).1 = s % (4 * k) := by
            have h1 : p ⟨s % (4 * k), Nat.mod_lt _ (by omega)⟩ = ⟨0, by omega⟩ := by
              simp only [p, Equiv.trans_apply, rotBy, rotFin, revPermFin, Equiv.coe_fn_mk]
              have hm : ((4 * k - s % (4 * k)) % (4 * k) + s) % (4 * k) = 0 := by
                have := mod_sub_add_cancel (by omega : 1 ≤ 4 * k) 0 s (by omega)
                simpa using this
              have hidx : (⟨((4 * k - s % (4 * k)) % (4 * k) + s) % (4 * k), Nat.mod_lt _ (by omega)⟩ : Fin (4 * k)) = ⟨0, by omega⟩ :=
                Fin.ext hm
              rw [hidx, hq0]
            exact congrArg Fin.val (p.injective ((Equiv.apply_symm_apply p ⟨0, by omega⟩).trans h1.symm))
          dsimp only [p]; rw [← Equiv.trans_assoc, hrot_rev, Equiv.trans_assoc, hp0]
          have hms : (4 * k - (s % (4 * k)) % (4 * k)) = 4 * k - s % (4 * k) := by rw [Nat.mod_mod]
          rw [hms, ← Equiv.trans_assoc (rotBy _)]
          have hrc : (rotBy (4 * k - s % (4 * k))).trans (rotBy s) = Equiv.refl _ := by
            apply Equiv.ext; intro i; ext; simp only [Equiv.trans_apply, rotBy, rotFin, Equiv.coe_fn_mk, Equiv.refl_apply]
            exact mod_sub_add_cancel (by omega) i.1 s i.2
          rw [hrc, Equiv.refl_trans]
        have hnot_can : (revPermFin (by omega)).trans q ∉ canHamCyc hk := by
          intro hmem
          have hlt := (Finset.mem_filter.mp hmem).2.2
          have h1 : ((revPermFin (by omega)).trans q) ⟨1, by omega⟩ = q ⟨4 * k - 1, by omega⟩ := by
            rw [Equiv.trans_apply, hrev1]
          have h2 : ((revPermFin (by omega)).trans q) ⟨4 * k - 1, by omega⟩ = q ⟨1, by omega⟩ := by
            rw [Equiv.trans_apply, hrevLast]
          rw [h1, h2] at hlt; exact lt_asymm hq1lt hlt
        dsimp only [toCan]
        change (if (rotBy (p.symm ⟨0, by omega⟩).1).trans p ∈ canHamCyc hk
          then (rotBy (p.symm ⟨0, by omega⟩).1).trans p
          else (revPermFin (by omega)).trans ((rotBy (p.symm ⟨0, by omega⟩).1).trans p)) = q
        rw [hq0_eq, if_neg hnot_can]
        apply Equiv.ext; intro i; simp only [Equiv.trans_apply]
        congr 1; exact Equiv.symm_apply_apply (revPermFin (by omega)) i
      dsimp only [fromCan]
      split_ifs
      · exact hto_rot _
      · exact hto_rev _
    · intro p hp
      rw [htoCan_sum T' p, htoCan_sum T p, hp_diff p hp]
  rw [hstep1]
  -- Step 2: Expand `∑ bOri ∈ evenOri, ∏ j, arcDir T (bOri j) (p j) (p (j+1))` via `Finset.prod_add`!
  have hstep2 : ∀ p ∈ pathsBA,
      (∑ bOri ∈ evenOri, ∏ j : Fin (4 * k - 1),
        arcDir T (bOri (j.1 : ZMod 4)) (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) =
      ∑ S : Finset (Fin (4 * k - 1)),
        (∏ j ∈ S, T.adj (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) *
          if 3 ≤ ((Finset.univ \ S).image (fun j : Fin (4 * k - 1) => (j.1 : ZMod 4))).card
          then (1 : ZMod 2) else 0 := fun p _ => by
    have hrewrite : ∀ bOri : ZMod 4 → Bool,
        (∏ j : Fin (4 * k - 1), arcDir T (bOri (j.1 : ZMod 4)) (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) =
        ∑ S : Finset (Fin (4 * k - 1)),
          (∏ j ∈ S, T.adj (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) *
          (∏ j ∈ Finset.univ \ S, if bOri (j.1 : ZMod 4) then (0 : ZMod 2) else 1) := fun bOri => by
      have heach : ∀ j : Fin (4 * k - 1),
          arcDir T (bOri (j.1 : ZMod 4)) (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) =
          T.adj (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) +
            (if bOri (j.1 : ZMod 4) then (0 : ZMod 2) else 1) := fun j => by
        have hne : p ⟨j.1, by omega⟩ ≠ p ⟨j.1 + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (p.injective h); dsimp only at this; omega
        cases bOri (j.1 : ZMod 4)
        · simp only [arcDir, Bool.false_eq_true, ↓reduceIte]
          have hc := T.complete (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) hne
          have h2 : (1 : ZMod 2) + 1 = 0 := by decide
          linear_combination hc - T.adj (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) * h2
        · simp [arcDir]
      simp_rw [heach]
      rw [Finset.prod_add, Finset.powerset_univ]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [← Finset.mul_sum]
    congr 1
    have hprod_eq : ∀ bOri : ZMod 4 → Bool,
        (∏ j ∈ Finset.univ \ S, if bOri (j.1 : ZMod 4) then (0 : ZMod 2) else 1) =
        if ∀ r ∈ (Finset.univ \ S).image (fun j : Fin (4 * k - 1) => (j.1 : ZMod 4)), bOri r = false
        then (1 : ZMod 2) else 0 := fun bOri => by
      by_cases hall : ∀ r ∈ (Finset.univ \ S).image (fun j : Fin (4 * k - 1) => (j.1 : ZMod 4)), bOri r = false
      · rw [if_pos hall]
        refine Finset.prod_eq_one (fun j hj => ?_)
        have hb : bOri (j.1 : ZMod 4) = false := hall _ (Finset.mem_image_of_mem _ hj)
        simp [hb]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨r, hr, hne⟩
        rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
        have hb : bOri (j.1 : ZMod 4) = true := by cases h : bOri (j.1 : ZMod 4) <;> simp_all
        exact Finset.prod_eq_zero hj (by simp [hb])
    simp_rw [hprod_eq]
    exact evenOri_zeroOn_parity _
  rw [Finset.sum_congr rfl hstep2, ← Finset.sum_product']
  -- Step 3: Filter out pairs with `|univ \ S| ≤ 2` (which have `card < 3`, contributing `0`) and group by
  -- the unordered forest `(Q_start, {Q₁, ..., Q_r}, Q_end)`!
  let Pairs := Equiv.Perm (Fin (4 * k)) × Finset (Fin (4 * k - 1))
  let GoodPairs : Finset Pairs :=
    (pathsBA ×ˢ (Finset.univ : Finset (Finset (Fin (4 * k - 1))))).filter
      (fun ps => 3 ≤ (Finset.univ \ ps.2).card)
  have hfilter : (∑ ps ∈ pathsBA ×ˢ (Finset.univ : Finset (Finset (Fin (4 * k - 1)))),
      (∏ j ∈ ps.2, T.adj (ps.1 ⟨j.1, by omega⟩) (ps.1 ⟨j.1 + 1, by omega⟩)) *
        if 3 ≤ ((Finset.univ \ ps.2).image (fun j : Fin (4 * k - 1) => (j.1 : ZMod 4))).card
        then (1 : ZMod 2) else 0) =
      ∑ ps ∈ GoodPairs,
        (∏ j ∈ ps.2, T.adj (ps.1 ⟨j.1, by omega⟩) (ps.1 ⟨j.1 + 1, by omega⟩)) *
          if 3 ≤ ((Finset.univ \ ps.2).image (fun j : Fin (4 * k - 1) => (j.1 : ZMod 4))).card
          then (1 : ZMod 2) else 0 := by
    symm
    refine Finset.sum_filter_of_ne (fun ps _ hne => ?_)
    by_contra hlt
    apply hne
    have hle : ((Finset.univ \ ps.2).image (fun j : Fin (4 * k - 1) => (j.1 : ZMod 4))).card ≤
        (Finset.univ \ ps.2).card := Finset.card_image_le
    rw [if_neg (by omega), mul_zero]
  rw [hfilter]
  -- Extract the unordered forest `forestKey (p, S) = (Q_start, internalSegs.toFinset, Q_end)`
  let forestKey (ps : Pairs) : List (Fin (4 * k)) × Finset (List (Fin (4 * k))) × List (Fin (4 * k)) :=
    let segs := sliceAtGaps ps.1 ps.2
    (segs.headD [], (segs.drop 1 |>.dropLast).toFinset, segs.getLastD [])
  rw [← Finset.sum_fiberwise_of_maps_to (t := GoodPairs.image forestKey) (g := forestKey)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_eq_zero (fun key hkey => ?_)
  -- Pick a representative `ps₀ ∈ GoodPairs` in the fiber of `key`!
  rcases Finset.mem_image.mp hkey with ⟨ps₀, hps₀, hkey_eq⟩
  -- For every `ps` in the fiber of `key`:
  --   `segs = sliceAtGaps ps.1 ps.2` has `segs.headD [] = key.1`, `segs.getLastD [] = key.2.2`,
  --   and `mid := (segs.drop 1).dropLast` is a Nodup list with `mid.toFinset = key.2.1`!
  have hsegs_basic : ∀ ps ∈ GoodPairs,
      let segs := sliceAtGaps ps.1 ps.2
      4 ≤ segs.length ∧
      segs.Nodup ∧
      (∀ s ∈ segs, s ≠ []) ∧
      segs.flatten = (List.finRange (4 * k)).map ps.1 ∧
      segs = [segs.headD []] ++ (segs.drop 1).dropLast ++ [segs.getLastD []] ∧
      ((segs.drop 1).dropLast).Nodup ∧
      ((segs.drop 1).dropLast).length = (Finset.univ \ ps.2).card - 1 := fun ps hps => by
    have h3 : 3 ≤ (Finset.univ \ ps.2).card := (Finset.mem_filter.mp hps).2
    have hpr := sliceAtGaps_go_props ps.1 ps.2 (4 * k) 0 [] (by omega) (by omega)
    dsimp only [sliceAtGaps] at *
    have hflat : (sliceAtGaps.go ps.1 ps.2 0 []).flatten = (List.finRange (4 * k)).map ps.1 := by
      simpa using hpr.1
    have hne_seg : ∀ s ∈ sliceAtGaps.go ps.1 ps.2 0 [], s ≠ [] := hpr.2.1
    have hgaps : ∀ (j : ℕ) (hj : j + 1 < 4 * k),
        ((⟨j, by omega⟩ : Fin (4 * k - 1)) ∉ ps.2 ↔
          ∃ r < (sliceAtGaps.go ps.1 ps.2 0 []).length - 1,
            j + 1 = (((sliceAtGaps.go ps.1 ps.2 0 []).take (r + 1)).map List.length).sum) := by
      intro j hj; simpa using hpr.2.2 j hj (Nat.zero_le j)
    -- Map `r ∈ Fin ((segs.length) - 1)` bijectively to `j ∈ Finset.univ \ ps.2`!
    set segs := sliceAtGaps.go ps.1 ps.2 0 []
    have hsum_strict : ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ segs.length →
        ((segs.take r₁).map List.length).sum < ((segs.take r₂).map List.length).sum := by
      intro r₁ r₂ hlt hle
      have hsplit : segs.take r₂ = segs.take r₁ ++ (segs.drop r₁).take (r₂ - r₁) := by
        have h1 := (List.take_append_drop r₁ (segs.take r₂)).symm
        rw [List.take_take, Nat.min_eq_left (le_of_lt hlt), List.drop_take] at h1
        exact h1
      rw [hsplit, List.map_append, List.sum_append]
      have hpos : 0 < (((segs.drop r₁).take (r₂ - r₁)).map List.length).sum := by
        have hmem : segs[r₁]'(by omega) ∈ (segs.drop r₁).take (r₂ - r₁) := by
          have : ((segs.drop r₁).take (r₂ - r₁))[0]'(by simp; omega) = segs[r₁]'(by omega) := by
            simp
          rw [← this]; exact List.getElem_mem _
        have hlen_pos : 0 < (segs[r₁]'(by omega)).length := List.length_pos_of_ne_nil (hne_seg _ (List.getElem_mem _))
        have hle_sum : (segs[r₁]'(by omega)).length ≤ (((segs.drop r₁).take (r₂ - r₁)).map List.length).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hmem)
        omega
      omega
    have hsum_lt_4k : ∀ r : ℕ, r < segs.length - 1 →
        1 ≤ ((segs.take (r + 1)).map List.length).sum ∧ ((segs.take (r + 1)).map List.length).sum < 4 * k := by
      intro r hr
      have htot : (segs.map List.length).sum = 4 * k := by
        rw [← List.length_flatten, hflat, List.length_map, List.length_finRange]
      have h1 := hsum_strict 0 (r + 1) (by omega) (by omega)
      have h2 := hsum_strict (r + 1) segs.length (by omega) le_rfl
      simp only [List.take_zero, List.map_nil, List.sum_nil, List.take_length, htot] at h1 h2
      omega
    have hcard_gaps : (Finset.univ \ ps.2).card = segs.length - 1 := by
      symm
      rw [← Finset.card_range (segs.length - 1)]
      refine Finset.card_bij
        (fun r hr => ⟨((segs.take (r + 1)).map List.length).sum - 1, by
          have := hsum_lt_4k r (Finset.mem_range.mp hr); omega⟩)
        (fun r hr => by
          have hlt := hsum_lt_4k r (Finset.mem_range.mp hr)
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact (hgaps _ (by omega)).mpr ⟨r, Finset.mem_range.mp hr, by omega⟩)
        (fun r₁ h1 r₂ h2 h => by
          have hv : ((segs.take (r₁ + 1)).map List.length).sum = ((segs.take (r₂ + 1)).map List.length).sum := by
            have := congrArg Fin.val h; dsimp only at this
            have := hsum_lt_4k r₁ (Finset.mem_range.mp h1)
            have := hsum_lt_4k r₂ (Finset.mem_range.mp h2); omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hsum_strict (r₁ + 1) (r₂ + 1) (by omega) (by have := Finset.mem_range.mp h2; omega); omega
          · have := hsum_strict (r₂ + 1) (r₁ + 1) (by omega) (by have := Finset.mem_range.mp h1; omega); omega)
        (fun j hj => by
          have hnot : j ∉ ps.2 := (Finset.mem_sdiff.mp hj).2
          rcases (hgaps j.1 (by omega)).mp hnot with ⟨r, hr, hsum⟩
          exact ⟨r, Finset.mem_range.mpr hr, Fin.ext (by dsimp only; omega)⟩)
    have hlen4 : 4 ≤ segs.length := by omega
    -- `segs.Nodup` because `segs.flatten = map ps.1 finRange` is `Nodup` and every `seg` is nonempty!
    have hflat_nodup : segs.flatten.Nodup := by
      rw [hflat]; exact (List.nodup_finRange (4 * k)).map ps.1.injective
    have hsegs_nodup : segs.Nodup := by
      have hgen : ∀ L : List (List (Fin (4 * k))), L.flatten.Nodup → (∀ s ∈ L, s ≠ []) → L.Nodup := by
        intro L; induction L with
        | nil => intros; simp
        | cons s tl ih =>
          intro hnd hne
          simp only [List.flatten_cons, List.nodup_append] at hnd
          refine List.nodup_cons.mpr ⟨?_, ih hnd.2.1 (fun x hx => hne x (List.mem_cons_of_mem _ hx))⟩
          intro hmem
          rcases List.exists_mem_of_ne_nil _ (hne s List.mem_cons_self) with ⟨v, hv⟩
          exact hnd.2.2 v hv v (List.mem_flatten.mpr ⟨s, hmem, hv⟩) rfl
      exact hgen segs hflat_nodup hne_seg
    have hgetLastD_eq : ∀ (L : List (List (Fin (4 * k)))) (hL : L ≠ []), L.getLastD [] = L.getLast hL := by
      intro L; induction L with
      | nil => intro h; exact absurd rfl h
      | cons x tl ih =>
        intro _
        cases tl with
        | nil => rfl
        | cons y tl' => exact ih (List.cons_ne_nil _ _)
    have hdecomp : segs = [segs.headD []] ++ (segs.drop 1).dropLast ++ [segs.getLastD []] := by
      cases hsegs : segs with
      | nil => rw [hsegs] at hlen4; simp at hlen4
      | cons hd tl =>
        simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, List.cons_append]
        congr 1
        have htl_ne : tl ≠ [] := by intro h; rw [hsegs, h] at hlen4; simp at hlen4
        have hlast : (hd :: tl).getLastD [] = tl.getLast htl_ne := by
          rw [hgetLastD_eq (hd :: tl) (List.cons_ne_nil _ _), List.getLast_cons htl_ne]
        rw [hlast]
        exact (List.dropLast_append_getLast htl_ne).symm
    have hmid_nodup : ((segs.drop 1).dropLast).Nodup :=
      (hsegs_nodup.drop).sublist (List.dropLast_sublist _)
    have hmid_len : ((segs.drop 1).dropLast).length = (Finset.univ \ ps.2).card - 1 := by
      simp only [List.length_dropLast, List.length_drop]; omega
    exact ⟨hlen4, hsegs_nodup, hne_seg, hflat, hdecomp, hmid_nodup, hmid_len⟩
  -- Fix an enumeration `e : Fin r ≃ key.2.1` of the `r` distinct internal segments!
  let r : ℕ := key.2.1.card
  let e : Fin r ≃ {s // s ∈ key.2.1} := Fintype.equivFinOfCardEq (by simp [r]) |>.symm
  -- All elements of the fiber have the EXACT SAME `T`-product weight `W_key`!
  let W_key : ZMod 2 := segWeight T key.1 * (∏ s ∈ key.2.1, segWeight T s) * segWeight T key.2.2
  have hfiber_wt : ∀ ps ∈ GoodPairs.filter (fun ps => forestKey ps = key),
      (∏ j ∈ ps.2, T.adj (ps.1 ⟨j.1, by omega⟩) (ps.1 ⟨j.1 + 1, by omega⟩)) = W_key := fun ps hps => by
    have hgood := (Finset.mem_filter.mp hps).1
    have hfk := (Finset.mem_filter.mp hps).2
    have hb := hsegs_basic ps hgood
    have hpr := sliceAtGaps_go_props ps.1 ps.2 (4 * k) 0 [] (by omega) (by omega)
    set segs := sliceAtGaps ps.1 ps.2
    have hgw := segWeight_append_gap T segs ps.1 ps.2 (by omega) hb.2.2.2.1 hb.2.2.1
      (fun j hj => by simpa [segs, sliceAtGaps] using hpr.2.2 j hj (Nat.zero_le j))
    rw [hgw]
    have hhd : segs.headD [] = key.1 := congrArg Prod.fst hfk
    have hmid_set : ((segs.drop 1).dropLast).toFinset = key.2.1 := congrArg (fun x => x.2.1) hfk
    have hlast : segs.getLastD [] = key.2.2 := congrArg (fun x => x.2.2) hfk
    conv_lhs => rw [hb.2.2.2.2.1]
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hhd, hlast]
    have hmid_prod : (((segs.drop 1).dropLast).map (segWeight T)).prod = ∏ s ∈ key.2.1, segWeight T s := by
      rw [← hmid_set, List.prod_toFinset _ hb.2.2.2.2.2.1]
    rw [hmid_prod]
  -- Biject the fiber `GoodPairs.filter (fun ps => forestKey ps = key)` with `Equiv.Perm (Fin r)`!
  let b₀ : ZMod 4 := ((key.1.length - 1 : ℕ) : ZMod 4)
  let c : Fin r → ZMod 4 := fun i => ((e i).1.length : ZMod 4)
  have hfiber_sum : (∑ ps ∈ GoodPairs.filter (fun ps => forestKey ps = key),
      (∏ j ∈ ps.2, T.adj (ps.1 ⟨j.1, by omega⟩) (ps.1 ⟨j.1 + 1, by omega⟩)) *
        if 3 ≤ ((Finset.univ \ ps.2).image (fun j : Fin (4 * k - 1) => (j.1 : ZMod 4))).card
        then (1 : ZMod 2) else 0) =
      W_key * ∑ π : Equiv.Perm (Fin r),
        if 3 ≤ (partialSumsSet b₀ c π).card then (1 : ZMod 2) else 0 := by
    rw [Finset.mul_sum]
    -- Helper: build `(p, S)` from `π : Equiv.Perm (Fin r)`!
    let buildSegs (π : Equiv.Perm (Fin r)) : List (List (Fin (4 * k))) :=
      [key.1] ++ (List.finRange r).map (fun i => (e (π i)).1) ++ [key.2.2]
    have hbuild_len : ∀ π : Equiv.Perm (Fin r), (buildSegs π).flatten.length = 4 * k := fun π => by
      have hb0 := hsegs_basic ps₀ hps₀
      set segs0 := sliceAtGaps ps₀.1 ps₀.2
      have hhd0 : segs0.headD [] = key.1 := congrArg Prod.fst hkey_eq
      have hmid0 : ((segs0.drop 1).dropLast).toFinset = key.2.1 := congrArg (fun x => x.2.1) hkey_eq
      have hlast0 : segs0.getLastD [] = key.2.2 := congrArg (fun x => x.2.2) hkey_eq
      have htot0 : segs0.flatten.length = 4 * k := by rw [hb0.2.2.2.1]; simp
      have hsum_mid : ((List.finRange r).map (fun i => (e (π i)).1.length)).sum =
          (((segs0.drop 1).dropLast).map List.length).sum := by
        have h1 : ((List.finRange r).map (fun i => (e (π i)).1.length)).sum =
            ∑ i : Fin r, (e (π i)).1.length := by
          rw [← List.sum_toFinset _ (List.nodup_finRange r)]; simp [Fin.sum_univ_def]
        -- Even simpler: `List.sum_map` over `finRange` equals `Finset.sum` over `univ`!
        have h1' : ((List.finRange r).map (fun i => (e (π i)).1.length)).sum =
            ∑ s ∈ key.2.1, s.length := by
          have hfr : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
            intro n f; rw [Fin.sum_univ_def]
          rw [hfr]
          refine Fintype.sum_equiv (π.trans e) (fun i => (e (π i)).1.length) (fun s => s.1.length) (fun _ => rfl) |>.trans ?_
          rw [Finset.sum_coe_sort]
        have h2' : (((segs0.drop 1).dropLast).map List.length).sum = ∑ s ∈ key.2.1, s.length := by
          rw [← hmid0, List.sum_toFinset _ hb0.2.2.2.2.2.1]
        exact h1'.trans h2'.symm
      rw [List.length_flatten]
      simp only [buildSegs, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.map_map]
      have hdecomp0 := congrArg (fun L => (L.map List.length).sum) hb0.2.2.2.2.1
      rw [← List.length_flatten, htot0] at hdecomp0
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hhd0, hlast0] at hdecomp0
      change key.1.length + ((List.finRange r).map (fun i => (e (π i)).1.length)).sum + key.2.2.length = 4 * k
      rw [hsum_mid, ← hdecomp0]
    have hbuild_nodup : ∀ π : Equiv.Perm (Fin r), (buildSegs π).flatten.Nodup := fun π => by
      have hb0 := hsegs_basic ps₀ hps₀
      set segs0 := sliceAtGaps ps₀.1 ps₀.2
      have hhd0 : segs0.headD [] = key.1 := congrArg Prod.fst hkey_eq
      have hmid0 : ((segs0.drop 1).dropLast).toFinset = key.2.1 := congrArg (fun x => x.2.1) hkey_eq
      have hlast0 : segs0.getLastD [] = key.2.2 := congrArg (fun x => x.2.2) hkey_eq
      have hperm_mid : ((List.finRange r).map (fun i => (e (π i)).1)).Perm ((segs0.drop 1).dropLast) := by
        refine (List.perm_ext_iff_of_nodup ?_ hb0.2.2.2.2.2.1).mpr (fun s => ?_)
        · exact (List.nodup_finRange r).map (fun a b h => π.injective (e.injective (Subtype.ext h)))
        · simp only [List.mem_map, List.mem_finRange, true_and]
          rw [← List.mem_toFinset, hmid0]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e (π i)).2, fun hs => ⟨π.symm (e.symm ⟨s, hs⟩), by simp⟩⟩
      have hperm_all : (buildSegs π).Perm segs0 := by
        rw [hb0.2.2.2.2.1, hhd0, hlast0]
        dsimp only [buildSegs]
        exact (List.Perm.refl [key.1] |>.append hperm_mid).append (List.Perm.refl [key.2.2])
      have hflat_perm : (buildSegs π).flatten.Perm segs0.flatten := hperm_all.flatten
      have hnd0 : segs0.flatten.Nodup := by rw [hb0.2.2.2.1]; exact (List.nodup_finRange (4 * k)).map ps₀.1.injective
      exact hflat_perm.nodup_iff.mpr hnd0
    -- Construct the permutation `pOf π : Equiv.Perm (Fin (4 * k))` and edge-set `sOf π` from `buildSegs π`!
    let pOf (π : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (4 * k)) :=
      Equiv.ofBijective (fun i : Fin (4 * k) => (buildSegs π).flatten[i.1]'(by rw [hbuild_len π]; exact i.2))
        (Finite.injective_iff_bijective.mp (fun i₁ i₂ h => by
          have hinj := List.nodup_iff_injective_getElem.mp (hbuild_nodup π)
          have hfin := hinj (a₁ := ⟨i₁.1, by rw [hbuild_len π]; exact i₁.2⟩)
            (a₂ := ⟨i₂.1, by rw [hbuild_len π]; exact i₂.2⟩) h
          exact Fin.ext (Fin.mk.inj hfin)))
    let sOf (π : Equiv.Perm (Fin r)) : Finset (Fin (4 * k - 1)) :=
      Finset.univ.filter (fun j =>
        ¬ ∃ m < (buildSegs π).length - 1, j.1 + 1 = (((buildSegs π).take (m + 1)).map List.length).sum)
    -- Show `sliceAtGaps (pOf π) (sOf π) = buildSegs π`!
    have hslice_build : ∀ π : Equiv.Perm (Fin r), sliceAtGaps (pOf π) (sOf π) = buildSegs π := fun π => by
      -- Two lists of nonempty segments with identical flatten and identical cumulative boundary sums are EQUAL!
      have hb0 := hsegs_basic ps₀ hps₀
      set segs0 := sliceAtGaps ps₀.1 ps₀.2
      have hhd0 : segs0.headD [] = key.1 := congrArg Prod.fst hkey_eq
      have hmid0 : ((segs0.drop 1).dropLast).toFinset = key.2.1 := congrArg (fun x => x.2.1) hkey_eq
      have hlast0 : segs0.getLastD [] = key.2.2 := congrArg (fun x => x.2.2) hkey_eq
      have hdec0 : segs0 = [key.1] ++ (segs0.drop 1).dropLast ++ [key.2.2] := by
        have h := hb0.2.2.2.2.1
        change segs0 = [segs0.headD []] ++ (segs0.drop 1).dropLast ++ [segs0.getLastD []] at h
        rwa [hhd0, hlast0] at h
      have hbuild_ne : ∀ s ∈ buildSegs π, s ≠ [] := by
        intro s hs
        simp only [buildSegs, List.mem_append, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at hs
        rcases hs with (rfl | ⟨i, rfl⟩) | rfl
        · have hmem : key.1 ∈ segs0 := by rw [hdec0]; simp
          exact hb0.2.2.1 _ hmem
        · have hmem : (e (π i)).1 ∈ segs0 := by
            have hm : (e (π i)).1 ∈ (segs0.drop 1).dropLast := by rw [← List.mem_toFinset, hmid0]; exact (e (π i)).2
            rw [hdec0]; exact List.mem_append_left _ (List.mem_append_right _ hm)
          exact hb0.2.2.1 _ hmem
        · have hmem : key.2.2 ∈ segs0 := by rw [hdec0]; simp
          exact hb0.2.2.1 _ hmem
      have hpr := sliceAtGaps_go_props (pOf π) (sOf π) (4 * k) 0 [] (by omega) (by omega)
      set L1 := sliceAtGaps (pOf π) (sOf π)
      set L2 := buildSegs π
      have hflat1 : L1.flatten = L2.flatten := by
        have h1 : L1.flatten = (List.finRange (4 * k)).map (pOf π) := by simpa [L1, sliceAtGaps] using hpr.1
        rw [h1]
        apply List.ext_getElem (by rw [List.length_map, List.length_finRange, hbuild_len π])
        intro idx h1' h2'
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, pOf, Equiv.ofBijective_apply]
        rfl
      have hgaps_eq : ∀ j : ℕ, j + 1 < 4 * k →
          ((∃ m < L1.length - 1, j + 1 = ((L1.take (m + 1)).map List.length).sum) ↔
           (∃ m < L2.length - 1, j + 1 = ((L2.take (m + 1)).map List.length).sum)) := fun j hj => by
        have h1 : (⟨j, by omega⟩ : Fin (4 * k - 1)) ∉ sOf π ↔
            ∃ m < L1.length - 1, j + 1 = ((L1.take (m + 1)).map List.length).sum := by
          simpa [L1, sliceAtGaps] using hpr.2.2 j hj (Nat.zero_le j)
        rw [← h1]
        simp only [sOf, Finset.mem_filter, Finset.mem_univ, true_and, not_not]; rfl
      -- General list uniqueness: same flatten, all nonempty, same boundary sums ⇒ `L1 = L2`!
      have huniq : ∀ (A B : List (List (Fin (4 * k)))),
          A.flatten = B.flatten → (∀ s ∈ A, s ≠ []) → (∀ s ∈ B, s ≠ []) →
          (∀ j : ℕ, j + 1 < A.flatten.length →
            ((∃ m < A.length - 1, j + 1 = ((A.take (m + 1)).map List.length).sum) ↔
             (∃ m < B.length - 1, j + 1 = ((B.take (m + 1)).map List.length).sum))) →
          A = B := by
        intro A; induction A with
        | nil =>
          intro B hfl _ hneB _
          cases B with
          | nil => rfl
          | cons b tl =>
            have := hneB b List.mem_cons_self
            simp only [List.flatten_nil, List.flatten_cons, List.nil_eq, List.append_eq_nil_iff] at hfl
            exact absurd hfl.1 this
        | cons a tlA ihA =>
          intro B hfl hneA hneB hbd
          cases B with
          | nil =>
            have := hneA a List.mem_cons_self
            simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at hfl
            exact absurd hfl.1 this
          | cons b tlB =>
            have ha_pos : 0 < a.length := List.length_pos_of_ne_nil (hneA a List.mem_cons_self)
            have hb_pos : 0 < b.length := List.length_pos_of_ne_nil (hneB b List.mem_cons_self)
            have hlen_eq : a.length = b.length := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hlt_tot : a.length < (a :: tlA).flatten.length := by
                  rw [hfl]; simp only [List.flatten_cons, List.length_append]; omega
                have htlA_ne : tlA ≠ [] := by
                  intro h; subst h; simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hlt_tot; omega
                have h1 : ∃ m < (a :: tlA).length - 1, (a.length - 1) + 1 = (((a :: tlA).take (m + 1)).map List.length).sum :=
                  ⟨0, by cases tlA with | nil => exact absurd rfl htlA_ne | cons _ _ => simp, by simp; omega⟩
                rcases (hbd (a.length - 1) (by omega)).mp h1 with ⟨m, _, hsum⟩
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hsum; omega
              · have hlt_tot : b.length < (a :: tlA).flatten.length := by
                  simp only [List.flatten_cons, List.length_append]; omega
                have htlB_ne : tlB ≠ [] := by
                  intro h; subst h; rw [hfl] at hlt_tot
                  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hlt_tot; omega
                have h2 : ∃ m < (b :: tlB).length - 1, (b.length - 1) + 1 = (((b :: tlB).take (m + 1)).map List.length).sum :=
                  ⟨0, by cases tlB with | nil => exact absurd rfl htlB_ne | cons _ _ => simp, by simp; omega⟩
                rcases (hbd (b.length - 1) (by omega)).mpr h2 with ⟨m, _, hsum⟩
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hsum; omega
            simp only [List.flatten_cons] at hfl
            have hab_eq : a = b ∧ tlA.flatten = tlB.flatten := List.append_inj hfl hlen_eq
            rcases hab_eq with ⟨rfl, htl_fl⟩
            congr 1
            refine ihA tlB htl_fl (fun s hs => hneA s (List.mem_cons_of_mem _ hs))
              (fun s hs => hneB s (List.mem_cons_of_mem _ hs)) (fun j hj => ?_)
            have hj' := hbd (j + a.length) (by simp only [List.flatten_cons, List.length_append]; omega)
            have hconv : ∀ (tl : List (List (Fin (4 * k)))),
                (∃ m < (a :: tl).length - 1, j + a.length + 1 = (((a :: tl).take (m + 1)).map List.length).sum) ↔
                (∃ m < tl.length - 1, j + 1 = ((tl.take (m + 1)).map List.length).sum) := fun tl => by
              constructor
              · rintro ⟨m, hm, hsum⟩
                cases m with
                | zero => simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, add_zero] at hsum; omega
                | succ m' =>
                  simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons, List.map_cons,
                    List.sum_cons] at hm hsum
                  exact ⟨m', by omega, by omega⟩
              · rintro ⟨m, hm, hsum⟩
                refine ⟨m + 1, by simp; omega, ?_⟩
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
            rwa [hconv tlA, hconv tlB] at hj'
      exact huniq L1 L2 hflat1 hpr.2.1 hbuild_ne (by rw [hflat1, hbuild_len π]; exact hgaps_eq)
    -- Show `((Finset.univ \ sOf π).image (fun j => (j.1 : ZMod 4))) = partialSumsSet b₀ c π`!
    have hgap_mod4 : ∀ π : Equiv.Perm (Fin r),
        ((Finset.univ \ sOf π).image (fun j : Fin (4 * k - 1) => (j.1 : ZMod 4))) =
        partialSumsSet b₀ c π := fun π => by
      have hb0 := hsegs_basic ps₀ hps₀
      set segs0 := sliceAtGaps ps₀.1 ps₀.2
      have hhd0 : segs0.headD [] = key.1 := congrArg Prod.fst hkey_eq
      have hlast0 : segs0.getLastD [] = key.2.2 := congrArg (fun x => x.2.2) hkey_eq
      have hkey1_pos : 1 ≤ key.1.length := by
        have hmem : key.1 ∈ segs0 := by rw [hb0.2.2.2.2.1, hhd0]; simp
        exact List.length_pos_of_ne_nil (hb0.2.2.1 _ hmem)
      have hkey2_pos : 1 ≤ key.2.2.length := by
        have hmem : key.2.2 ∈ segs0 := by rw [hb0.2.2.2.2.1, hlast0]; simp
        exact List.length_pos_of_ne_nil (hb0.2.2.1 _ hmem)
      have hblen : (buildSegs π).length = r + 2 := by simp [buildSegs]
      have htake_sum : ∀ m : Fin (r + 1),
          (((buildSegs π).take (m.1 + 1)).map List.length).sum =
          key.1.length + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m.1), (e (π j)).1.length := fun m => by
        have htk : (buildSegs π).take (m.1 + 1) =
            key.1 :: ((List.finRange r).take m.1).map (fun i => (e (π i)).1) := by
          dsimp only [buildSegs]
          rw [List.singleton_append, List.cons_append, List.take_succ_cons, List.take_append_of_le_length (by simp; omega),
            List.map_take]
        rw [htk, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        have hfr : ∀ (l : ℕ) (hl : l ≤ r),
            (((List.finRange r).take l).map (fun i => (e (π i)).1.length)).sum =
            ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < l), (e (π j)).1.length := by
          intro l; induction l with
          | zero => intro _; simp
          | succ l ihl =>
            intro hl
            have htk2 : (List.finRange r).take (l + 1) = (List.finRange r).take l ++ [⟨l, by omega⟩] := by
              rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
            rw [htk2, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ihl (by omega)]
            have hfil : Finset.univ.filter (fun j : Fin r => j.1 < l + 1) =
                insert ⟨l, by omega⟩ (Finset.univ.filter (fun j : Fin r => j.1 < l)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [hfil, Finset.sum_insert (by simp), add_comm]
        exact hfr m.1 (by omega)
      ext z
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, sOf, Finset.mem_filter,
        not_not, partialSumsSet, hblen]
      constructor
      · rintro ⟨j, ⟨m, hm, hsum⟩, rfl⟩
        refine ⟨⟨m, by omega⟩, ?_⟩
        rw [htake_sum ⟨m, by omega⟩] at hsum
        dsimp only at hsum
        have hcast : ((j.1 : ℕ) : ZMod 4) =
            ((key.1.length - 1 : ℕ) : ZMod 4) +
            ∑ x ∈ Finset.univ.filter (fun x : Fin r => x.1 < m), ((e (π x)).1.length : ZMod 4) := by
          have heqN : j.1 = (key.1.length - 1) + ∑ x ∈ Finset.univ.filter (fun x : Fin r => x.1 < m), (e (π x)).1.length := by omega
          rw [heqN, Nat.cast_add, Nat.cast_sum]
        exact hcast.symm
      · rintro ⟨m, rfl⟩
        let Ssum := key.1.length + ∑ x ∈ Finset.univ.filter (fun x : Fin r => x.1 < m.1), (e (π x)).1.length
        have hSsum_lt : Ssum < 4 * k := by
          have htot := hbuild_len π
          rw [List.length_flatten] at htot
          have hle_sum : Ssum + key.2.2.length ≤ ((buildSegs π).map List.length).sum := by
            have h1 : (((buildSegs π).take (m.1 + 1)).map List.length).sum +
                (((buildSegs π).drop (m.1 + 1)).map List.length).sum = ((buildSegs π).map List.length).sum := by
              rw [← List.sum_append, ← List.map_append, List.take_append_drop]
            have hlast_mem : key.2.2 ∈ (buildSegs π).drop (m.1 + 1) := by
              have hlen_drop : (buildSegs π).length - (m.1 + 1) ≥ 1 := by omega
              have hne_drop : (buildSegs π).drop (m.1 + 1) ≠ [] := by
                intro h; have := congrArg List.length h; simp at this; omega
              have hgl : ((buildSegs π).drop (m.1 + 1)).getLast hne_drop = key.2.2 := by
                rw [List.getLast_drop]; simp [buildSegs]
              rw [← hgl]; exact List.getLast_mem hne_drop
            have hle2 : key.2.2.length ≤ (((buildSegs π).drop (m.1 + 1)).map List.length).sum :=
              List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hlast_mem)
            have := htake_sum m
            omega
          omega
        refine ⟨⟨Ssum - 1, by omega⟩, ⟨m.1, by omega, by dsimp only; rw [htake_sum m]; omega⟩, ?_⟩
        dsimp only [b₀, c]
        have heqN : Ssum - 1 = (key.1.length - 1) +
            ∑ x ∈ Finset.univ.filter (fun x : Fin r => x.1 < m.1), (e (π x)).1.length := by omega
        rw [heqN, Nat.cast_add, Nat.cast_sum]
    -- Now invoke `Finset.sum_bij'` between the fiber and `Equiv.Perm (Fin r)`!
    symm
    refine Finset.sum_bij'
      (fun π _ => (pOf π, sOf π))
      (fun ps hps =>
        -- Extract `π : Equiv.Perm (Fin r)` from `(sliceAtGaps ps.1 ps.2).drop 1 |>.dropLast`!
        let mid := ((sliceAtGaps ps.1 ps.2).drop 1).dropLast
        have hgood := (Finset.mem_filter.mp hps).1
        have hfk := (Finset.mem_filter.mp hps).2
        have hb := hsegs_basic ps hgood
        have hmid_set : mid.toFinset = key.2.1 := congrArg (fun x => x.2.1) hfk
        have hmid_len : mid.length = r := by
          rw [← List.toFinset_card_of_nodup hb.2.2.2.2.2.1, hmid_set]
        Equiv.ofBijective (fun i : Fin r =>
          e.symm ⟨mid[i.1]'(by rw [hmid_len]; exact i.2), by rw [← hmid_set, List.mem_toFinset]; exact List.getElem_mem _⟩)
          (Finite.injective_iff_bijective.mp (fun i₁ i₂ h => by
            have h1 := congrArg Subtype.val (e.symm.injective h)
            have hinj := List.nodup_iff_injective_getElem.mp hb.2.2.2.2.2.1
            have hfin := hinj (a₁ := ⟨i₁.1, by rw [hmid_len]; exact i₁.2⟩)
              (a₂ := ⟨i₂.1, by rw [hmid_len]; exact i₂.2⟩) h1
            exact Fin.ext (Fin.mk.inj hfin))))
      (fun π _ => by
        -- Prove `(pOf π, sOf π) ∈ GoodPairs.filter (fun ps => forestKey ps = key)`!
        have hb0 := hsegs_basic ps₀ hps₀
        have hp0_mem := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hps₀).1).1).2
        set segs0 := sliceAtGaps ps₀.1 ps₀.2
        have hhd0 : segs0.headD [] = key.1 := congrArg Prod.fst hkey_eq
        have hmid0 : ((segs0.drop 1).dropLast).toFinset = key.2.1 := congrArg (fun x => x.2.1) hkey_eq
        have hlast0 : segs0.getLastD [] = key.2.2 := congrArg (fun x => x.2.2) hkey_eq
        have hkey1_ne : key.1 ≠ [] := by
          have hmem : key.1 ∈ segs0 := by rw [hb0.2.2.2.2.1, hhd0]; simp
          exact hb0.2.2.1 _ hmem
        have hkey2_ne : key.2.2 ≠ [] := by
          have hmem : key.2.2 ∈ segs0 := by rw [hb0.2.2.2.2.1, hlast0]; simp
          exact hb0.2.2.1 _ hmem
        have hp_b : pOf π ⟨0, by omega⟩ = b := by
          have h0 : (buildSegs π).flatten[0]'(by rw [hbuild_len π]; omega) = key.1[0]'(List.length_pos_of_ne_nil hkey1_ne) := by
            simp [buildSegs, List.getElem_append_left (List.length_pos_of_ne_nil hkey1_ne)]
          have h0' : segs0.flatten[0]'(by rw [hb0.2.2.2.1]; simp; omega) = key.1[0]'(List.length_pos_of_ne_nil hkey1_ne) := by
            have hdec := congrArg List.flatten hb0.2.2.2.2.1
            simp only [hhd0, List.flatten_append, List.flatten_singleton, List.append_assoc] at hdec
            simp [hdec, List.getElem_append_left (List.length_pos_of_ne_nil hkey1_ne)]
          have h0'' : segs0.flatten[0]'(by rw [hb0.2.2.2.1]; simp; omega) = b := by
            simp [hb0.2.2.2.1, hp0_mem.1]
          exact h0.trans (h0'.symm.trans h0'')
        have hp_a : pOf π ⟨4 * k - 1, by omega⟩ = a := by
          have hbf_ne : (buildSegs π).flatten ≠ [] := by
            intro h; have := congrArg List.length h; rw [hbuild_len π] at this; simp at this; omega
          have hl : (buildSegs π).flatten.getLast hbf_ne = key.2.2.getLast hkey2_ne := by
            simp only [buildSegs, List.flatten_append, List.flatten_singleton]
            rw [List.getLast_append_of_ne_nil _ hkey2_ne]
          have hs0_ne : segs0.flatten ≠ [] := by
            intro h; have := congrArg List.length h; rw [hb0.2.2.2.1] at this; simp at this; omega
          have hl' : segs0.flatten.getLast hs0_ne = key.2.2.getLast hkey2_ne := by
            have hdec := congrArg List.flatten hb0.2.2.2.2.1
            simp only [hlast0, List.flatten_append, List.flatten_singleton] at hdec
            simp only [hdec, List.getLast_append_of_ne_nil _ hkey2_ne]
          have hl'' : segs0.flatten.getLast hs0_ne = a := by
            rw [List.getLast_eq_getElem]; simp [hb0.2.2.2.1, hp0_mem.2]
          have hget : pOf π ⟨4 * k - 1, by omega⟩ = (buildSegs π).flatten.getLast hbf_ne := by
            rw [List.getLast_eq_getElem]; simp [pOf, hbuild_len π]
          exact hget.trans (hl.trans (hl'.symm.trans hl''))
        have h3gaps : 3 ≤ (Finset.univ \ sOf π).card := by
          have hr_ge : 2 ≤ r := by
            have h30 : 3 ≤ (Finset.univ \ ps₀.2).card := (Finset.mem_filter.mp hps₀).2
            have hlen0 := hb0.2.2.2.2.2.2
            have hcard0 : r = ((segs0.drop 1).dropLast).length := by
              dsimp only [r]; rw [← hmid0, List.toFinset_card_of_nodup hb0.2.2.2.2.2.1]
            omega
          -- Every `m < r + 1` gives a distinct gap in `Finset.univ \ sOf π`!
          have hpr := sliceAtGaps_go_props (pOf π) (sOf π) (4 * k) 0 [] (by omega) (by omega)
          have hcard_eq : (Finset.univ \ sOf π).card = r + 1 := by
            rw [← Finset.card_range (r + 1)]
            have hblen : (buildSegs π).length = r + 2 := by simp [buildSegs]
            have hne_b : ∀ s ∈ buildSegs π, s ≠ [] := by
              intro s hs; rw [← hslice_build π] at hs; exact hpr.2.1 s hs
            have hsum_strict : ∀ m₁ m₂ : ℕ, m₁ < m₂ → m₂ ≤ (buildSegs π).length →
                (((buildSegs π).take m₁).map List.length).sum < (((buildSegs π).take m₂).map List.length).sum := by
              intro m₁ m₂ hlt hle
              have h1 := (List.take_append_drop m₁ ((buildSegs π).take m₂)).symm
              rw [List.take_take, Nat.min_eq_left (le_of_lt hlt), List.drop_take] at h1
              rw [h1, List.map_append, List.sum_append]
              have hmem : (buildSegs π)[m₁]'(by omega) ∈ ((buildSegs π).drop m₁).take (m₂ - m₁) := by
                have : (((buildSegs π).drop m₁).take (m₂ - m₁))[0]'(by simp; omega) = (buildSegs π)[m₁]'(by omega) := by simp
                rw [← this]; exact List.getElem_mem _
              have hpos : 0 < ((buildSegs π)[m₁]'(by omega)).length := List.length_pos_of_ne_nil (hne_b _ (List.getElem_mem _))
              have hle_s : ((buildSegs π)[m₁]'(by omega)).length ≤ ((((buildSegs π).drop m₁).take (m₂ - m₁)).map List.length).sum :=
                List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hmem)
              omega
            have hsum_bd : ∀ m : ℕ, m < r + 1 →
                1 ≤ (((buildSegs π).take (m + 1)).map List.length).sum ∧ (((buildSegs π).take (m + 1)).map List.length).sum < 4 * k := by
              intro m hm
              have htot : ((buildSegs π).map List.length).sum = 4 * k := by rw [← List.length_flatten, hbuild_len π]
              have h1 := hsum_strict 0 (m + 1) (by omega) (by omega)
              have h2 := hsum_strict (m + 1) (buildSegs π).length (by omega) le_rfl
              simp only [List.take_zero, List.map_nil, List.sum_nil, List.take_length, htot] at h1 h2
              omega
            symm
            refine Finset.card_bij (fun m hm => ⟨(((buildSegs π).take (m + 1)).map List.length).sum - 1, by
                have := hsum_bd m (Finset.mem_range.mp hm); omega⟩)
              (fun m hm => by
                have := hsum_bd m (Finset.mem_range.mp hm)
                have hmlt := Finset.mem_range.mp hm
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, sOf, Finset.mem_filter, not_not]
                exact ⟨m, by rw [hblen]; omega, by omega⟩)
              (fun m₁ h1 m₂ h2 heq => by
                have hv : (((buildSegs π).take (m₁ + 1)).map List.length).sum = (((buildSegs π).take (m₂ + 1)).map List.length).sum := by
                  have := congrArg Fin.val heq; dsimp only at this
                  have := hsum_bd m₁ (Finset.mem_range.mp h1); have := hsum_bd m₂ (Finset.mem_range.mp h2); omega
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have := hsum_strict (m₁ + 1) (m₂ + 1) (by omega) (by have := Finset.mem_range.mp h2; omega); omega
                · have := hsum_strict (m₂ + 1) (m₁ + 1) (by omega) (by have := Finset.mem_range.mp h1; omega); omega)
              (fun j hj => by
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, sOf, Finset.mem_filter, not_not] at hj
                rcases hj with ⟨m, hm, hsum⟩
                exact ⟨m, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩)
          omega
        have hfk : forestKey (pOf π, sOf π) = key := by
          simp only [forestKey, hslice_build π]
          have hhd_b : (buildSegs π).headD [] = key.1 := by simp [buildSegs]
          have hlast_b : (buildSegs π).getLastD [] = key.2.2 := by
            have hgl : ∀ (L : List (List (Fin (4 * k)))) (x : List (Fin (4 * k))), (L ++ [x]).getLastD [] = x := by
              intro L x; induction L with
              | nil => rfl
              | cons a tl ih =>
                cases tl with
                | nil => rfl
                | cons b tl' => exact ih
            exact hgl _ _
          refine Prod.ext hhd_b (Prod.ext ?_ hlast_b)
          have hmid : (((buildSegs π).drop 1).dropLast) = (List.finRange r).map (fun i => (e (π i)).1) := by
            simp [buildSegs, List.dropLast_append_of_ne_nil]
          rw [hmid]
          ext s; simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e (π i)).2, fun hs => ⟨π.symm (e.symm ⟨s, hs⟩), by simp⟩⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_b, hp_a⟩, Finset.mem_univ _⟩, h3gaps⟩, hfk⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun π _ => by
        apply Equiv.ext; intro i
        simp only [Equiv.ofBijective_apply]
        have hmid : (((sliceAtGaps (pOf π) (sOf π)).drop 1).dropLast) =
            (List.finRange r).map (fun j => (e (π j)).1) := by
          rw [hslice_build π]; simp [buildSegs, List.dropLast_append_of_ne_nil]
        have hlt_mid : i.1 < (((sliceAtGaps (pOf π) (sOf π)).drop 1).dropLast).length := by
          rw [hmid, List.length_map, List.length_finRange]; exact i.2
        have helem : (((sliceAtGaps (pOf π) (sOf π)).drop 1).dropLast)[i.1]'hlt_mid = (e (π i)).1 := by
          simp only [hmid, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext helem)
      (fun ps hps => by
        have hgood := (Finset.mem_filter.mp hps).1
        have hfk := (Finset.mem_filter.mp hps).2
        have hb := hsegs_basic ps hgood
        set segs := sliceAtGaps ps.1 ps.2
        have hhd : segs.headD [] = key.1 := congrArg Prod.fst hfk
        have hmid_set : ((segs.drop 1).dropLast).toFinset = key.2.1 := congrArg (fun x => x.2.1) hfk
        have hlast : segs.getLastD [] = key.2.2 := congrArg (fun x => x.2.2) hfk
        have hmid_len : ((segs.drop 1).dropLast).length = r := by
          rw [← List.toFinset_card_of_nodup hb.2.2.2.2.2.1, hmid_set]
        have hdec : segs = [key.1] ++ (segs.drop 1).dropLast ++ [key.2.2] := by
          have h := hb.2.2.2.2.1
          change segs = [segs.headD []] ++ (segs.drop 1).dropLast ++ [segs.getLastD []] at h
          rwa [hhd, hlast] at h
        set π := Equiv.ofBijective (fun i : Fin r =>
          e.symm ⟨((segs.drop 1).dropLast)[i.1]'(by rw [hmid_len]; exact i.2),
            by rw [← hmid_set, List.mem_toFinset]; exact List.getElem_mem _⟩) _
        have hbuild_eq : buildSegs π = segs := by
          rw [hdec]
          dsimp only [buildSegs]
          congr 2
          apply List.ext_getElem (by rw [List.length_map, List.length_finRange, hmid_len])
          intro idx h1 h2
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, π, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · apply Equiv.ext; intro i
          change (buildSegs π).flatten[i.1]'(by rw [hbuild_len π]; exact i.2) = ps.1 i
          have hfl_eq : (buildSegs π).flatten = (List.finRange (4 * k)).map ps.1 := by
            rw [hbuild_eq]; exact hb.2.2.2.1
          simp only [hfl_eq, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
        · ext j
          simp only [sOf, Finset.mem_filter, Finset.mem_univ, true_and, hbuild_eq]
          have hpr := sliceAtGaps_go_props ps.1 ps.2 (4 * k) 0 [] (by omega) (by omega)
          have hj : j ∉ ps.2 ↔ ∃ m < segs.length - 1, j.1 + 1 = ((segs.take (m + 1)).map List.length).sum := by
            simpa [segs, sliceAtGaps] using hpr.2.2 j.1 (by omega) (Nat.zero_le j.1)
          rw [← hj, not_not])
      (fun π _ => by
        have hpr := sliceAtGaps_go_props (pOf π) (sOf π) (4 * k) 0 [] (by omega) (by omega)
        have hflat : (buildSegs π).flatten = (List.finRange (4 * k)).map (pOf π) := by
          rw [← hslice_build π]; simpa [sliceAtGaps] using hpr.1
        have hne_b : ∀ s ∈ buildSegs π, s ≠ [] := by
          intro s hs; rw [← hslice_build π] at hs; exact hpr.2.1 s hs
        have hgw := segWeight_append_gap T (buildSegs π) (pOf π) (sOf π) (by omega) hflat hne_b
          (fun j hj => by simp [sOf])
        have hwt_eq : (∏ j ∈ sOf π, T.adj (pOf π ⟨j.1, by omega⟩) (pOf π ⟨j.1 + 1, by omega⟩)) = W_key := by
          rw [hgw]
          simp only [buildSegs, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
            List.map_map]
          congr 1; congr 1
          have hfr : ∀ {n : ℕ} (f : Fin n → ZMod 2), ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
            intro n f; rw [Fin.prod_univ_def]
          change ((List.finRange r).map (fun i => segWeight T (e (π i)).1)).prod = ∏ s ∈ key.2.1, segWeight T s
          rw [hfr]
          refine Fintype.prod_equiv (π.trans e) (fun i => segWeight T (e (π i)).1) (fun s => segWeight T s.1)
            (fun _ => rfl) |>.trans ?_
          rw [Finset.prod_coe_sort]
        rw [hwt_eq, hgap_mod4 π])
  rw [hfiber_sum, partialSumsMod4_even r b₀ c, mul_zero]

/-- The standard transitive tournament on `Fin m` (`u → v` iff `u.1 < v.1`). -/
def transTour (m : ℕ) : Tournament (Fin m) where
  adj u v := if u.1 < v.1 then 1 else 0
  irrefl v := by simp
  complete u v huv := by
    have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    by_cases h : u.1 < v.1
    · have h2 : ¬ v.1 < u.1 := by omega
      simp [h, h2]
    · have h2 : v.1 < u.1 := by omega
      simp [h, h2]

/-- **Staircase Determinant Criterion over `ZMod 2`:**
For disjoint `k`-subsets `A, B ⊆ Fin m`, `blockDet (transTour m).adj A B = 1` iff their sorted
elements strictly interleave: `a₀ < b₀ < a₁ < b₁ < ... < a_{k-1} < b_{k-1}`. -/
lemma blockDet_trans_eq_one_iff {m k : ℕ} (A B : Finset (Fin m))
    (hA : A.card = k) (hB : B.card = k) (hdisj : Disjoint A B) :
    blockDet (Matrix.of (transTour m).adj) A B = 1 ↔
      (∀ i : Fin k, (A.orderIsoOfFin hA i).1 < (B.orderIsoOfFin hB i).1) ∧
      (∀ (i : Fin k) (hi : i.1 + 1 < k), (B.orderIsoOfFin hB i).1 < (A.orderIsoOfFin hA ⟨i.1 + 1, hi⟩).1) := by
  let a : Fin k → Fin m := fun i => (A.orderIsoOfFin hA i).1
  let b : Fin k → Fin m := fun i => (B.orderIsoOfFin hB i).1
  have ha_mono : StrictMono a := fun i j hij => (A.orderIsoOfFin hA).strictMono hij
  have hb_mono : StrictMono b := fun i j hij => (B.orderIsoOfFin hB).strictMono hij
  have hab_ne : ∀ i j : Fin k, a i ≠ b j := fun i j h =>
    Finset.disjoint_left.mp hdisj (A.orderIsoOfFin hA i).2 (by change a i ∈ B; rw [h]; exact (B.orderIsoOfFin hB j).2)
  let M : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of (fun i j => if (a i).1 < (b j).1 then 1 else 0)
  have hdet : blockDet (Matrix.of (transTour m).adj) A B = M.det := by
    let eA : Fin k ≃ {x // x ∈ A} := (A.orderIsoOfFin hA).toEquiv
    let eB : Fin k ≃ {x // x ∈ B} := (B.orderIsoOfFin hB).toEquiv
    rw [blockDet_eq_det _ _ _ eA eB]; congr 1
  rw [hdet]
  constructor
  · intro hM1
    -- Part 1: `∀ i, a i < b i` (else lower-left zero block kills every permutation term!)
    have h1 : ∀ i : Fin k, a i < b i := by
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨j, hj⟩
      have hzero : M.det = 0 := by
        rw [det_zmod2_eq_sum_perm_col]
        refine Finset.sum_eq_zero (fun σ _ => ?_)
        -- Some `i ≥ j` must satisfy `σ i ≤ j` by pigeonhole!
        have hex : ∃ i : Fin k, j.1 ≤ i.1 ∧ (σ i).1 ≤ j.1 := by
          by_contra hall; push Not at hall
          have hsub : (Finset.univ.filter (fun i : Fin k => j.1 ≤ i.1)).image σ ⊆
              Finset.univ.filter (fun i : Fin k => j.1 < i.1) := by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i (Finset.mem_filter.mp hi).2⟩
          have hc1 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ σ.injective] at hc1
          have hstrict : (Finset.univ.filter (fun i : Fin k => j.1 < i.1)) ⊂
              (Finset.univ.filter (fun i : Fin k => j.1 ≤ i.1)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hx).2⟩, ?_⟩
            intro heq
            have hmem : j ∈ Finset.univ.filter (fun i : Fin k => j.1 < i.1) := by rw [heq]; simp
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
          have := Finset.card_lt_card hstrict; omega
        rcases hex with ⟨i, hi, hσi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hle1 : b (σ i) ≤ b j := hb_mono.monotone hσi
        have hle2 : a j ≤ a i := ha_mono.monotone hi
        have hle3 : (b (σ i)).1 ≤ (a i).1 := le_trans (le_trans hle1 hj) hle2
        simp only [M, Matrix.of_apply, if_neg (not_lt.mpr hle3)]
      rw [hzero] at hM1; revert hM1; decide
    -- Part 2: `∀ i hi, b i < a (i + 1)` (else at the SMALLEST failing `j`, rows `j` and `j+1` are identical!)
    have h2 : ∀ (i : Fin k) (hi : i.1 + 1 < k), b i < a ⟨i.1 + 1, hi⟩ := by
      by_contra hnot; push Not at hnot
      let bad := Finset.univ.filter (fun i : Fin k => ∃ hi : i.1 + 1 < k, a ⟨i.1 + 1, hi⟩ ≤ b i)
      have hne_bad : bad.Nonempty := by
        rcases hnot with ⟨i, hi, hle⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hle⟩⟩
      let j := bad.min' hne_bad
      rcases (Finset.mem_filter.mp (Finset.min'_mem bad hne_bad)).2 with ⟨hj_lt, hj_le⟩
      have hrow_eq : M j = M ⟨j.1 + 1, hj_lt⟩ := by
        funext l
        simp only [M, Matrix.of_apply]
        by_cases hlj : j.1 ≤ l.1
        · have hbl : b j ≤ b l := hb_mono.monotone hlj
          have h1' : a j < a ⟨j.1 + 1, hj_lt⟩ := ha_mono (by simp [Fin.lt_def])
          have hlt2 : (a ⟨j.1 + 1, hj_lt⟩).1 < (b l).1 := lt_of_le_of_ne (le_trans hj_le hbl) (fun h => hab_ne _ _ (Fin.ext h))
          have hlt1 : (a j).1 < (b l).1 := lt_trans h1' hlt2
          rw [if_pos hlt1, if_pos hlt2]
        · have hlt_lj : l.1 < j.1 := by omega
          have hl_not_bad : l ∉ bad := fun hm => not_le.mpr hlt_lj (Finset.min'_le bad l hm)
          have hbl_lt : b l < a ⟨l.1 + 1, by omega⟩ := by
            by_contra hle; push Not at hle
            exact hl_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hle⟩)
          have ha_le : a ⟨l.1 + 1, by omega⟩ ≤ a j := ha_mono.monotone (by simp [Fin.le_def]; omega)
          have ha_lt : a j < a ⟨j.1 + 1, hj_lt⟩ := ha_mono (by simp [Fin.lt_def])
          have hnot1 : ¬ (a j).1 < (b l).1 := not_lt.mpr (le_of_lt (lt_of_lt_of_le hbl_lt ha_le))
          have hnot2 : ¬ (a ⟨j.1 + 1, hj_lt⟩).1 < (b l).1 := not_lt.mpr (le_of_lt (lt_trans (lt_of_lt_of_le hbl_lt ha_le) ha_lt))
          rw [if_neg hnot1, if_neg hnot2]
      have hne_idx : j ≠ ⟨j.1 + 1, hj_lt⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hzero : M.det = 0 := Matrix.det_zero_of_row_eq hne_idx hrow_eq
      rw [hzero] at hM1; revert hM1; decide
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have htri : M.BlockTriangular id := by
      intro i j hij
      have hij' : j.1 < i.1 := hij
      have hbj : b j < a ⟨j.1 + 1, by omega⟩ := h2 j (by omega)
      have ha_le : a ⟨j.1 + 1, by omega⟩ ≤ a i := ha_mono.monotone (by simp [Fin.le_def]; omega)
      have hnot : ¬ (a i).1 < (b j).1 := not_lt.mpr (le_of_lt (lt_of_lt_of_le hbj ha_le))
      simp only [M, Matrix.of_apply, if_neg hnot]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one (fun i _ => ?_)
    have hlt : (a i).1 < (b i).1 := Fin.lt_def.mp (h1 i)
    simp only [M, Matrix.of_apply, if_pos hlt]

/-- **Link 4b (Transitive Base Case):**
For every `k ≥ 1`, `T_even hk (transTour (4 * k)) = 0`. -/
theorem Teven_trans_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    T_even hk (transTour (4 * k)) = 0 := by
  let T := transTour (4 * k)
  let bT2 : ZMod 4 → Bool := fun c => match c with | 0 => true | 1 => false | 2 => true | 3 => false
  let bT3 : ZMod 4 → Bool := fun c => match c with | 0 => true | 1 => true | 2 => false | 3 => false
  -- Any `b ∈ evenOri \ {bT2, bT3}` has an incoming arrow into `B₀ ∋ 0`, so `prod4Det = 0`!
  have hzero_in0 : ∀ (A B : Finset (Fin (4 * k))), ⟨0, by omega⟩ ∈ B →
      blockDet (Matrix.of T.adj) A B = 0 := fun A B h0B => by
    unfold blockDet
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm ⟨⟨0, by omega⟩, h0B⟩)) ?_
    simp only [Matrix.of_apply, Equiv.apply_symm_apply, T, transTour]
    exact if_neg (Nat.not_lt_zero _)
  have honly2 : ∀ col ∈ can4Part hk, ∀ b ∈ evenOri, b ≠ bT2 → b ≠ bT3 → prod4Det T col b = 0 := by
    intro col hcol b hb hne2 hne3
    have h0 : ⟨0, by omega⟩ ∈ colorClass col 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcol).2.1⟩
    have hbad : b 0 = false ∨ b 3 = true := by
      have hev := (Finset.mem_filter.mp hb).2
      cases h0b : b 0 <;> cases h1b : b 1 <;> cases h2b : b 2 <;> cases h3b : b 3 <;>
        simp [h0b, h1b, h2b, h3b] at hev ⊢
      · exfalso; apply hne2; funext c; fin_cases c
        · show b 0 = bT2 0; exact h0b
        · show b 1 = bT2 1; exact h1b
        · show b 2 = bT2 2; exact h2b
        · show b 3 = bT2 3; exact h3b
      · exfalso; apply hne3; funext c; fin_cases c
        · show b 0 = bT3 0; exact h0b
        · show b 1 = bT3 1; exact h1b
        · show b 2 = bT3 2; exact h2b
        · show b 3 = bT3 3; exact h3b
    unfold prod4Det
    rcases hbad with hb0 | hb3
    · refine Finset.prod_eq_zero (Finset.mem_univ (0 : ZMod 4)) ?_
      rw [hb0]
      -- `blockDet (fun u v => T.adj v u) B₀ B₁ = blockDet T.adj B₁ B₀ = 0`!
      have hrev : blockDet (Matrix.of (arcDir T false)) (colorClass col 0) (colorClass col (0 + 1)) =
          blockDet (Matrix.of T.adj) (colorClass col (0 + 1)) (colorClass col 0) := by
        unfold blockDet
        let invB : ({x // x ∈ colorClass col 0} ≃ {y // y ∈ colorClass col (0 + 1)}) ≃
            ({y // y ∈ colorClass col (0 + 1)} ≃ {x // x ∈ colorClass col 0}) :=
          { toFun := Equiv.symm, invFun := Equiv.symm, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        refine Fintype.sum_equiv invB _ _ (fun σ => Fintype.prod_equiv σ _ _ (fun x => by simp [invB, arcDir]))
      rw [hrev]; exact hzero_in0 _ _ h0
    · refine Finset.prod_eq_zero (Finset.mem_univ (3 : ZMod 4)) ?_
      have h31 : (3 : ZMod 4) + 1 = 0 := by decide
      rw [hb3, h31]
      exact hzero_in0 _ _ h0
  unfold T_even
  have hsum2 : (∑ col ∈ can4Part hk, ∑ b ∈ evenOri, prod4Det T col b) =
      (∑ col ∈ can4Part hk, prod4Det T col bT2) + (∑ col ∈ can4Part hk, prod4Det T col bT3) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun col hcol => ?_)
    have hbT2_mem : bT2 ∈ evenOri := by decide
    have hbT3_mem : bT3 ∈ evenOri := by decide
    have hne23 : bT2 ≠ bT3 := fun h => by have := congrFun h 1; simp [bT2, bT3] at this
    rw [← Finset.add_sum_erase _ _ hbT2_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne23.symm, hbT3_mem⟩)]
    have hrest : (∑ b ∈ (evenOri.erase bT2).erase bT3, prod4Det T col b) = 0 :=
      Finset.sum_eq_zero (fun b hb => honly2 col hcol b
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase hb))
    rw [hrest, add_zero]
  rw [hsum2]
  -- Helper: `blockDet (arcDir T false) A B = blockDet T.adj B A`
  have hblock_false : ∀ (A B : Finset (Fin (4 * k))),
      blockDet (Matrix.of (arcDir T false)) A B = blockDet (Matrix.of T.adj) B A := fun A B => by
    unfold blockDet
    let invB : ({x // x ∈ A} ≃ {y // y ∈ B}) ≃ ({y // y ∈ B} ≃ {x // x ∈ A}) :=
      { toFun := Equiv.symm, invFun := Equiv.symm, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    refine Fintype.sum_equiv invB _ _ (fun σ => Fintype.prod_equiv σ _ _ (fun x => by simp [invB, arcDir]))
  have hz4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  have hz01 : (0 : ZMod 4) ≠ 1 := by decide
  have hz02 : (0 : ZMod 4) ≠ 2 := by decide
  have hz03 : (0 : ZMod 4) ≠ 3 := by decide
  have hz12 : (1 : ZMod 4) ≠ 2 := by decide
  have hz13 : (1 : ZMod 4) ≠ 3 := by decide
  have hz23 : (2 : ZMod 4) ≠ 3 := by decide
  -- Split `k = 1` (exact count `1 + 1 = 0`) vs `k ≥ 2` (both sums vanish by top-pair swap involutions!)
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · -- `k = 1`: `N = 4`, `can4Part` has 3 elements: `(0,1,2,3)`, `(0,2,1,3)`, `(0,1,3,2)`!
    -- For `bT2`: ONLY `col2 = (0, 2, 1, 3)` (`A={0}, C={1}, B={2}, D={3}`) has `prod4Det = 1`!
    -- For `bT3`: ONLY `col3 = (0, 1, 3, 2)` (`A={0}, B={1}, D={2}, C={3}`) has `prod4Det = 1`!
    -- Hence `1 + 1 = 0`!
    let col1 : Fin (4 * 1) → ZMod 4 := fun v => match v.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
    let col2 : Fin (4 * 1) → ZMod 4 := fun v => match v.1 with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
    let col3 : Fin (4 * 1) → ZMod 4 := fun v => match v.1 with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
    have hmin_sing : ∀ (S : Finset (Fin (4 * 1))) (hS : S.Nonempty) (x : Fin (4 * 1)),
        S = {x} → S.min' hS = x := fun S hS x h => by subst h; simp
    have hblock_sing : ∀ (M : Matrix (Fin (4 * 1)) (Fin (4 * 1)) (ZMod 2)) (u v : Fin (4 * 1)),
        blockDet M {u} {v} = M u v := fun M u v => by
      let e1 : Fin 1 ≃ {x // x ∈ ({u} : Finset (Fin (4 * 1)))} :=
        { toFun := fun _ => ⟨u, Finset.mem_singleton_self u⟩
          invFun := fun _ => 0
          left_inv := fun i => by fin_cases i; rfl
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm }
      let e2 : Fin 1 ≃ {y // y ∈ ({v} : Finset (Fin (4 * 1)))} :=
        { toFun := fun _ => ⟨v, Finset.mem_singleton_self v⟩
          invFun := fun _ => 0
          left_inv := fun i => by fin_cases i; rfl
          right_inv := fun ⟨y, hy⟩ => Subtype.ext (Finset.mem_singleton.mp hy).symm }
      rw [blockDet_eq_det M {u} {v} e1 e2, Matrix.det_fin_one]
      rfl
    have hcc1 : colorClass col1 0 = {⟨0, by omega⟩} ∧ colorClass col1 1 = {⟨1, by omega⟩} ∧
        colorClass col1 2 = {⟨2, by omega⟩} ∧ colorClass col1 3 = {⟨3, by omega⟩} := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext x; fin_cases x <;> decide)
    have hcc2 : colorClass col2 0 = {⟨0, by omega⟩} ∧ colorClass col2 1 = {⟨2, by omega⟩} ∧
        colorClass col2 2 = {⟨1, by omega⟩} ∧ colorClass col2 3 = {⟨3, by omega⟩} := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext x; fin_cases x <;> decide)
    have hcc3 : colorClass col3 0 = {⟨0, by omega⟩} ∧ colorClass col3 1 = {⟨1, by omega⟩} ∧
        colorClass col3 2 = {⟨3, by omega⟩} ∧ colorClass col3 3 = {⟨2, by omega⟩} := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext x; fin_cases x <;> decide)
    have hcan1_eq : can4Part (by omega : 1 ≤ 1) = ({col1, col2, col3} : Finset (Fin (4 * 1) → ZMod 4)) := by
      have hmem1 : col1 ∈ can4Part (by omega : 1 ≤ 1) := by
        have h1ne : (colorClass col1 1).Nonempty := ⟨⟨1, by omega⟩, by rw [hcc1.2.1]; simp⟩
        have h3ne : (colorClass col1 3).Nonempty := ⟨⟨3, by omega⟩, by rw [hcc1.2.2.2]; simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun c => by rcases hz4 c with rfl | rfl | rfl | rfl <;> simp [hcc1]⟩, rfl, h1ne, h3ne, ?_⟩
        rw [hmin_sing _ h1ne _ hcc1.2.1, hmin_sing _ h3ne _ hcc1.2.2.2]; decide
      have hmem2 : col2 ∈ can4Part (by omega : 1 ≤ 1) := by
        have h1ne : (colorClass col2 1).Nonempty := ⟨⟨2, by omega⟩, by rw [hcc2.2.1]; simp⟩
        have h3ne : (colorClass col2 3).Nonempty := ⟨⟨3, by omega⟩, by rw [hcc2.2.2.2]; simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun c => by rcases hz4 c with rfl | rfl | rfl | rfl <;> simp [hcc2]⟩, rfl, h1ne, h3ne, ?_⟩
        rw [hmin_sing _ h1ne _ hcc2.2.1, hmin_sing _ h3ne _ hcc2.2.2.2]; decide
      have hmem3 : col3 ∈ can4Part (by omega : 1 ≤ 1) := by
        have h1ne : (colorClass col3 1).Nonempty := ⟨⟨1, by omega⟩, by rw [hcc3.2.1]; simp⟩
        have h3ne : (colorClass col3 3).Nonempty := ⟨⟨2, by omega⟩, by rw [hcc3.2.2.2]; simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun c => by rcases hz4 c with rfl | rfl | rfl | rfl <;> simp [hcc3]⟩, rfl, h1ne, h3ne, ?_⟩
        rw [hmin_sing _ h1ne _ hcc3.2.1, hmin_sing _ h3ne _ hcc3.2.2.2]; decide
      ext col
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hcol
        have hord := mem_ord4Part.mp (Finset.mem_filter.mp hcol).1
        have h0 : col ⟨0, by omega⟩ = 0 := (Finset.mem_filter.mp hcol).2.1
        rcases (Finset.mem_filter.mp hcol).2.2 with ⟨h1ne, h3ne, hlt⟩
        have hc_inj : Function.Injective col := by
          intro x y hxy; by_contra hne_xy
          have hge2 : 2 ≤ (colorClass col (col x)).card := by
            have hsub : ({x, y} : Finset (Fin (4 * 1))) ⊆ colorClass col (col x) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne_xy] at this; exact this
          have := hord (col x); omega
        have hlt_13 : ∀ x y : Fin (4 * 1), col x = 1 → col y = 3 → x < y := by
          intro x y hx hy
          rcases Finset.card_eq_one.mp (hord 1) with ⟨u1, hu1⟩
          rcases Finset.card_eq_one.mp (hord 3) with ⟨u3, hu3⟩
          have hx_mem : x ∈ ({u1} : Finset (Fin (4 * 1))) := by
            rw [← hu1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          have hy_mem : y ∈ ({u3} : Finset (Fin (4 * 1))) := by
            rw [← hu3]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          rw [Finset.mem_singleton.mp hx_mem, Finset.mem_singleton.mp hy_mem]
          rwa [hmin_sing _ h1ne u1 hu1, hmin_sing _ h3ne u3 hu3] at hlt
        have hne1 : col ⟨1, by omega⟩ ≠ 0 := fun h => by
          have := congrArg Fin.val (hc_inj (h.trans h0.symm)); dsimp at this; omega
        have hne2 : col ⟨2, by omega⟩ ≠ 0 := fun h => by
          have := congrArg Fin.val (hc_inj (h.trans h0.symm)); dsimp at this; omega
        have hne3 : col ⟨3, by omega⟩ ≠ 0 := fun h => by
          have := congrArg Fin.val (hc_inj (h.trans h0.symm)); dsimp at this; omega
        have h12 : col ⟨1, by omega⟩ ≠ col ⟨2, by omega⟩ := fun h => by
          have := congrArg Fin.val (hc_inj h); dsimp at this; omega
        have h13 : col ⟨1, by omega⟩ ≠ col ⟨3, by omega⟩ := fun h => by
          have := congrArg Fin.val (hc_inj h); dsimp at this; omega
        have h23 : col ⟨2, by omega⟩ ≠ col ⟨3, by omega⟩ := fun h => by
          have := congrArg Fin.val (hc_inj h); dsimp at this; omega
        rcases hz4 (col ⟨1, by omega⟩) with he1 | he1 | he1 | he1
        · exact absurd he1 hne1
        · rcases hz4 (col ⟨2, by omega⟩) with he2 | he2 | he2 | he2
          · exact absurd he2 hne2
          · exact absurd (he1.trans he2.symm) h12
          · rcases hz4 (col ⟨3, by omega⟩) with he3 | he3 | he3 | he3
            · exact absurd he3 hne3
            · exact absurd (he1.trans he3.symm) h13
            · exact absurd (he2.trans he3.symm) h23
            · left; funext v; fin_cases v; exact h0; exact he1; exact he2; exact he3
          · rcases hz4 (col ⟨3, by omega⟩) with he3 | he3 | he3 | he3
            · exact absurd he3 hne3
            · exact absurd (he1.trans he3.symm) h13
            · right; right; funext v; fin_cases v; exact h0; exact he1; exact he2; exact he3
            · exact absurd (he2.trans he3.symm) h23
        · rcases hz4 (col ⟨2, by omega⟩) with he2 | he2 | he2 | he2
          · exact absurd he2 hne2
          · rcases hz4 (col ⟨3, by omega⟩) with he3 | he3 | he3 | he3
            · exact absurd he3 hne3
            · exact absurd (he2.trans he3.symm) h23
            · exact absurd (he1.trans he3.symm) h13
            · right; left; funext v; fin_cases v; exact h0; exact he1; exact he2; exact he3
          · exact absurd (he1.trans he2.symm) h12
          · rcases hz4 (col ⟨3, by omega⟩) with he3 | he3 | he3 | he3
            · exact absurd he3 hne3
            · have hlt' := Fin.lt_def.mp (hlt_13 ⟨3, by omega⟩ ⟨2, by omega⟩ he3 he2); dsimp at hlt'; omega
            · exact absurd (he1.trans he3.symm) h13
            · exact absurd (he2.trans he3.symm) h23
        · rcases hz4 (col ⟨2, by omega⟩) with he2 | he2 | he2 | he2
          · exact absurd he2 hne2
          · have hlt' := Fin.lt_def.mp (hlt_13 ⟨2, by omega⟩ ⟨1, by omega⟩ he2 he1); dsimp at hlt'; omega
          · rcases hz4 (col ⟨3, by omega⟩) with he3 | he3 | he3 | he3
            · exact absurd he3 hne3
            · have hlt' := Fin.lt_def.mp (hlt_13 ⟨3, by omega⟩ ⟨1, by omega⟩ he3 he1); dsimp at hlt'; omega
            · exact absurd (he2.trans he3.symm) h23
            · exact absurd (he1.trans he3.symm) h13
          · exact absurd (he1.trans he2.symm) h12
      · rintro (rfl | rfl | rfl)
        · exact hmem1
        · exact hmem2
        · exact hmem3
    have hne12 : col1 ≠ col2 := fun h => by have := congrFun h ⟨1, by omega⟩; revert this; decide
    have hne13 : col1 ≠ col3 := fun h => by have := congrFun h ⟨2, by omega⟩; revert this; decide
    have hne23 : col2 ≠ col3 := fun h => by have := congrFun h ⟨1, by omega⟩; revert this; decide
    have hu4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have hprod_eval : ∀ (col : Fin (4 * 1) → ZMod 4) (b : ZMod 4 → Bool)
        (v0 v1 v2 v3 : Fin (4 * 1)),
        colorClass col 0 = {v0} → colorClass col 1 = {v1} →
        colorClass col 2 = {v2} → colorClass col 3 = {v3} →
        prod4Det (transTour (4 * 1)) col b =
          arcDir (transTour (4 * 1)) (b 0) v0 v1 *
          arcDir (transTour (4 * 1)) (b 1) v1 v2 *
          arcDir (transTour (4 * 1)) (b 2) v2 v3 *
          arcDir (transTour (4 * 1)) (b 3) v3 v0 := fun col b v0 v1 v2 v3 hv0 hv1 hv2 hv3 => by
      unfold prod4Det
      rw [hu4]
      have h01 : (0 : ZMod 4) ≠ 1 := by decide
      have h02 : (0 : ZMod 4) ≠ 2 := by decide
      have h03 : (0 : ZMod 4) ≠ 3 := by decide
      have h12 : (1 : ZMod 4) ≠ 2 := by decide
      have h13 : (1 : ZMod 4) ≠ 3 := by decide
      have h23 : (2 : ZMod 4) ≠ 3 := by decide
      have ha0 : (0 : ZMod 4) + 1 = 1 := by decide
      have ha1 : (1 : ZMod 4) + 1 = 2 := by decide
      have ha2 : (2 : ZMod 4) + 1 = 3 := by decide
      have ha3 : (3 : ZMod 4) + 1 = 0 := by decide
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true,
        ha0, ha1, ha2, ha3, hv0, hv1, hv2, hv3, hblock_sing, Matrix.of_apply, mul_assoc]
    have hval12 : prod4Det (transTour (4 * 1)) col1 bT2 = 0 := by
      rw [hprod_eval col1 bT2 _ _ _ _ hcc1.1 hcc1.2.1 hcc1.2.2.1 hcc1.2.2.2]; decide
    have hval22 : prod4Det (transTour (4 * 1)) col2 bT2 = 1 := by
      rw [hprod_eval col2 bT2 _ _ _ _ hcc2.1 hcc2.2.1 hcc2.2.2.1 hcc2.2.2.2]; decide
    have hval32 : prod4Det (transTour (4 * 1)) col3 bT2 = 0 := by
      rw [hprod_eval col3 bT2 _ _ _ _ hcc3.1 hcc3.2.1 hcc3.2.2.1 hcc3.2.2.2]; decide
    have hval13 : prod4Det (transTour (4 * 1)) col1 bT3 = 0 := by
      rw [hprod_eval col1 bT3 _ _ _ _ hcc1.1 hcc1.2.1 hcc1.2.2.1 hcc1.2.2.2]; decide
    have hval23 : prod4Det (transTour (4 * 1)) col2 bT3 = 0 := by
      rw [hprod_eval col2 bT3 _ _ _ _ hcc2.1 hcc2.2.1 hcc2.2.2.1 hcc2.2.2.2]; decide
    have hval33 : prod4Det (transTour (4 * 1)) col3 bT3 = 1 := by
      rw [hprod_eval col3 bT3 _ _ _ _ hcc3.1 hcc3.2.1 hcc3.2.2.1 hcc3.2.2.2]; decide
    have hcan1_eq' : can4Part hk = ({col1, col2, col3} : Finset (Fin (4 * 1) → ZMod 4)) := hcan1_eq
    rw [hcan1_eq']
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hne12, hne13, hne23, or_self, not_false_eq_true, T, hval12, hval22, hval32, hval13, hval23, hval33]
    decide
  · -- `k ≥ 2`: BOTH `bT2` and `bT3` sums vanish by top-pair swap involutions!
    -- Helper: disjointness of distinct color classes
    have hdisj_col : ∀ (col : Fin (4 * k) → ZMod 4) (c₁ c₂ : ZMod 4),
        c₁ ≠ c₂ → Disjoint (colorClass col c₁) (colorClass col c₂) := fun col c₁ c₂ hne => by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    -- Helper: characterizing `prod4Det T col bT2 = 1`
    have hT2_iff : ∀ col ∈ ord4Part k,
        prod4Det T col bT2 = 1 ↔
          blockDet (Matrix.of T.adj) (colorClass col 0) (colorClass col 1) = 1 ∧
          blockDet (Matrix.of T.adj) (colorClass col 2) (colorClass col 1) = 1 ∧
          blockDet (Matrix.of T.adj) (colorClass col 2) (colorClass col 3) = 1 ∧
          blockDet (Matrix.of T.adj) (colorClass col 0) (colorClass col 3) = 1 := fun col _ => by
      unfold prod4Det
      have huniv4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      rw [huniv4]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 4) ≠ 3 by decide,
        show (1 : ZMod 4) ≠ 2 by decide, show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
        or_self, not_false_eq_true]
      have hz : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 := by decide
      simp only [hz, bT2, hblock_false]
      have harc : Matrix.of (arcDir T true) = Matrix.of T.adj := by ext u v; rfl
      rw [harc]
      generalize blockDet (Matrix.of T.adj) (colorClass col 0) (colorClass col 1) = x0,
        blockDet (Matrix.of T.adj) (colorClass col 2) (colorClass col 1) = x1,
        blockDet (Matrix.of T.adj) (colorClass col 2) (colorClass col 3) = x2,
        blockDet (Matrix.of T.adj) (colorClass col 0) (colorClass col 3) = x3
      revert x0 x1 x2 x3; decide
    have hT3_iff : ∀ col ∈ ord4Part k,
        prod4Det T col bT3 = 1 ↔
          blockDet (Matrix.of T.adj) (colorClass col 0) (colorClass col 1) = 1 ∧
          blockDet (Matrix.of T.adj) (colorClass col 1) (colorClass col 2) = 1 ∧
          blockDet (Matrix.of T.adj) (colorClass col 3) (colorClass col 2) = 1 ∧
          blockDet (Matrix.of T.adj) (colorClass col 0) (colorClass col 3) = 1 := fun col _ => by
      unfold prod4Det
      have huniv4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      rw [huniv4]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 4) ≠ 3 by decide,
        show (1 : ZMod 4) ≠ 2 by decide, show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
        or_self, not_false_eq_true]
      have hz : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 := by decide
      simp only [hz, bT3, hblock_false]
      have harc : Matrix.of (arcDir T true) = Matrix.of T.adj := by ext u v; rfl
      rw [harc]
      generalize blockDet (Matrix.of T.adj) (colorClass col 0) (colorClass col 1) = x0,
        blockDet (Matrix.of T.adj) (colorClass col 1) (colorClass col 2) = x1,
        blockDet (Matrix.of T.adj) (colorClass col 3) (colorClass col 2) = x2,
        blockDet (Matrix.of T.adj) (colorClass col 0) (colorClass col 3) = x3
      revert x0 x1 x2 x3; decide
    -- Helper: swapping two adjacent elements `u < v` (`v.1 = u.1 + 1`) that are the MAXIMUM elements
    -- of `colorClass col 1` and `colorClass col 3` preserves `blockDet` with any `A` disjoint from `{u, v}`
    -- (and preserves `blockDet` into any `C` whose max element is `> v`)!
    let topSwap (x y : Fin (4 * k)) (col : Fin (4 * k) → ZMod 4) : Fin (4 * k) → ZMod 4 :=
      fun v => col (Equiv.swap x y v)
    have htopSwap_ord : ∀ x y col, col ∈ ord4Part k → topSwap x y col ∈ ord4Part k := fun x y col hcol => by
      rw [mem_ord4Part]; intro c
      have hbij : (colorClass (topSwap x y col) c).card = (colorClass col c).card := by
        refine Finset.card_bij (fun v _ => Equiv.swap x y v)
          (fun v hv => by simpa [colorClass, topSwap] using hv)
          (fun _ _ _ _ h => (Equiv.swap x y).injective h)
          (fun v hv => ⟨Equiv.swap x y v, by simpa [colorClass, topSwap] using hv, Equiv.swap_apply_self _ _ _⟩)
      rw [hbij]; exact (mem_ord4Part.mp hcol) c
    have htopSwap_det : ∀ (x y : Fin (4 * k)) (hx : x.1 + 1 = y.1) (A B : Finset (Fin (4 * k))),
        x ∈ B → y ∉ B → x ∉ A → y ∉ A →
        blockDet (Matrix.of T.adj) A ((B.erase x) ∪ {y}) = blockDet (Matrix.of T.adj) A B := by
      intro x y hx A B hxB hyB hxA hyA
      -- Every `a ∈ A` satisfies `a ≠ x` and `a ≠ y`, so `a < y ↔ a < x` (since `y = x + 1`)!
      have hlt_iff : ∀ a ∈ A, (a.1 < y.1 ↔ a.1 < x.1) := fun a ha => by
        have h1 : a.1 ≠ x.1 := fun h => hxA (Fin.ext h ▸ ha)
        have h2 : a.1 ≠ y.1 := fun h => hyA (Fin.ext h ▸ ha)
        omega
      let eB : {z // z ∈ B} ≃ {z // z ∈ (B.erase x) ∪ {y}} :=
        { toFun := fun z => if hz : z.1 = x then ⟨y, by simp⟩
            else ⟨z.1, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hz, z.2⟩)⟩
          invFun := fun z => if hz : z.1 = y then ⟨x, hxB⟩
            else ⟨z.1, by
              rcases Finset.mem_union.mp z.2 with h1 | h2
              · exact Finset.mem_of_mem_erase h1
              · exact absurd (Finset.mem_singleton.mp h2) hz⟩
          left_inv := fun z => by
            dsimp only; by_cases hz : z.1 = x
            · rw [dif_pos hz, dif_pos rfl]; exact Subtype.ext hz.symm
            · rw [dif_neg hz, dif_neg (fun h => hyB (by rw [← h]; exact z.2))]
          right_inv := fun z => by
            dsimp only; by_cases hz : z.1 = y
            · rw [dif_pos hz, dif_pos rfl]; exact Subtype.ext hz.symm
            · rw [dif_neg hz, dif_neg (by
                rcases Finset.mem_union.mp z.2 with h1 | h2
                · exact (Finset.mem_erase.mp h1).1
                · exact absurd (Finset.mem_singleton.mp h2) hz)] }
      unfold blockDet
      refine (Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) eB) _ _ (fun σ => ?_)).symm
      refine Finset.prod_congr rfl (fun a _ => ?_)
      have happ : ((Equiv.equivCongr (Equiv.refl _) eB) σ a) = eB (σ a) := rfl
      rw [happ]
      simp only [Matrix.of_apply, T, transTour, eB, Equiv.coe_fn_mk]
      by_cases hσ : (σ a).1 = x
      · rw [dif_pos hσ, hσ]; simp [hlt_iff a.1 a.2]
      · rw [dif_neg hσ]
    have htopSwap_det_left : ∀ (x y : Fin (4 * k)) (hx : x.1 + 1 = y.1) (B C : Finset (Fin (4 * k))),
        x ∈ B → y ∉ B → x ∉ C → y ∉ C →
        blockDet (Matrix.of T.adj) ((B.erase x) ∪ {y}) C = blockDet (Matrix.of T.adj) B C := by
      intro x y hx B C hxB hyB hxC hyC
      have hlt_iff : ∀ c ∈ C, (y.1 < c.1 ↔ x.1 < c.1) := fun c hc => by
        have h1 : c.1 ≠ x.1 := fun h => hxC (Fin.ext h ▸ hc)
        have h2 : c.1 ≠ y.1 := fun h => hyC (Fin.ext h ▸ hc)
        omega
      let eB : {z // z ∈ B} ≃ {z // z ∈ (B.erase x) ∪ {y}} :=
        { toFun := fun z => if hz : z.1 = x then ⟨y, by simp⟩
            else ⟨z.1, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hz, z.2⟩)⟩
          invFun := fun z => if hz : z.1 = y then ⟨x, hxB⟩
            else ⟨z.1, by
              rcases Finset.mem_union.mp z.2 with h1 | h2
              · exact Finset.mem_of_mem_erase h1
              · exact absurd (Finset.mem_singleton.mp h2) hz⟩
          left_inv := fun z => by
            dsimp only; by_cases hz : z.1 = x
            · rw [dif_pos hz, dif_pos rfl]; exact Subtype.ext hz.symm
            · rw [dif_neg hz, dif_neg (fun h => hyB (by rw [← h]; exact z.2))]
          right_inv := fun z => by
            dsimp only; by_cases hz : z.1 = y
            · rw [dif_pos hz, dif_pos rfl]; exact Subtype.ext hz.symm
            · rw [dif_neg hz, dif_neg (by
                rcases Finset.mem_union.mp z.2 with h1 | h2
                · exact (Finset.mem_erase.mp h1).1
                · exact absurd (Finset.mem_singleton.mp h2) hz)] }
      unfold blockDet
      refine (Fintype.sum_equiv (Equiv.equivCongr eB (Equiv.refl _)) _ _ (fun σ => ?_)).symm
      refine Fintype.prod_equiv eB _ _ (fun z => ?_)
      have happ : ((Equiv.equivCongr eB (Equiv.refl _)) σ (eB z)) = σ z := by
        change σ (eB.symm (eB z)) = σ z; rw [Equiv.symm_apply_apply]
      rw [happ]
      simp only [Matrix.of_apply, T, transTour, eB, Equiv.coe_fn_mk]
      by_cases hz : z.1 = x
      · rw [dif_pos hz, hz]; simp [hlt_iff (σ z).1 (σ z).2]
      · rw [dif_neg hz]
    -- Part 1 (`k ≥ 2`): `∑ col ∈ can4Part hk, prod4Det T col bT2 = 0` via swapping `u = 4*k - 2, v = 4*k - 1`!
    have hT2_zero : (∑ col ∈ can4Part hk, prod4Det T col bT2) = 0 := by
      let S2 := (can4Part hk).filter (fun col => prod4Det T col bT2 = 1)
      rw [← Finset.sum_filter_of_ne (p := fun col => prod4Det T col bT2 = 1)
        (fun col _ hne => by generalize prod4Det T col bT2 = z at hne ⊢; revert z hne; decide)]
      let u : Fin (4 * k) := ⟨4 * k - 2, by omega⟩
      let v : Fin (4 * k) := ⟨4 * k - 1, by omega⟩
      have huv_adj : u.1 + 1 = v.1 := by dsimp only [u, v]; omega
      have hT2_top : ∀ col ∈ S2,
          ((col u = 1 ∧ col v = 3) ∨ (col u = 3 ∧ col v = 1)) ∧
          ∀ (h1 : (colorClass col 1).Nonempty) (h3 : (colorClass col 3).Nonempty),
            (colorClass col 1).min' h1 < u ∧ (colorClass col 3).min' h3 < u := by
        intro col hcol
        have hcan := (Finset.mem_filter.mp hcol).1
        have hord := (Finset.mem_filter.mp hcan).1
        have h1 := (hT2_iff col hord).mp (Finset.mem_filter.mp hcol).2
        have hc := mem_ord4Part.mp hord
        have h01 := (blockDet_trans_eq_one_iff _ _ (hc 0) (hc 1) (hdisj_col col 0 1 (by decide))).mp h1.1
        have h21 := (blockDet_trans_eq_one_iff _ _ (hc 2) (hc 1) (hdisj_col col 2 1 (by decide))).mp h1.2.1
        have h23 := (blockDet_trans_eq_one_iff _ _ (hc 2) (hc 3) (hdisj_col col 2 3 (by decide))).mp h1.2.2.1
        have h03 := (blockDet_trans_eq_one_iff _ _ (hc 0) (hc 3) (hdisj_col col 0 3 (by decide))).mp h1.2.2.2
        let bmax := (colorClass col 1).orderIsoOfFin (hc 1) ⟨k - 1, by omega⟩
        let dmax := (colorClass col 3).orderIsoOfFin (hc 3) ⟨k - 1, by omega⟩
        -- Every element of `B₀` and `B₂` is strictly `< bmax` AND strictly `< dmax`!
        have hlt_bd : ∀ w : Fin (4 * k), col w = 0 ∨ col w = 2 → w < bmax.1 ∧ w < dmax.1 := by
          intro w hw
          rcases hw with hw0 | hw2
          · let i := ((colorClass col 0).orderIsoOfFin (hc 0)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩
            have hw_eq : w = ((colorClass col 0).orderIsoOfFin (hc 0) i).1 := by simp [i]
            rw [hw_eq]
            have hi_le : i ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
            exact ⟨lt_of_lt_of_le (h01.1 i) ((colorClass col 1).orderIsoOfFin (hc 1) |>.strictMono.monotone hi_le),
                   lt_of_lt_of_le (h03.1 i) ((colorClass col 3).orderIsoOfFin (hc 3) |>.strictMono.monotone hi_le)⟩
          · let i := ((colorClass col 2).orderIsoOfFin (hc 2)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩⟩
            have hw_eq : w = ((colorClass col 2).orderIsoOfFin (hc 2) i).1 := by simp [i]
            rw [hw_eq]
            have hi_le : i ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
            exact ⟨lt_of_lt_of_le (h21.1 i) ((colorClass col 1).orderIsoOfFin (hc 1) |>.strictMono.monotone hi_le),
                   lt_of_lt_of_le (h23.1 i) ((colorClass col 3).orderIsoOfFin (hc 3) |>.strictMono.monotone hi_le)⟩
        have hbd_ne : bmax.1 ≠ dmax.1 := fun h =>
          Finset.disjoint_left.mp (hdisj_col col 1 3 (by decide)) bmax.2 (h ▸ dmax.2)
        have h02_le_u : ∀ w : Fin (4 * k), col w = 0 ∨ col w = 2 → w < u := fun w hw => by
          have ⟨hwb, hwd⟩ := hlt_bd w hw
          show w.1 < 4 * k - 2
          have : bmax.1.1 ≠ dmax.1.1 := fun h => hbd_ne (Fin.ext h)
          have := bmax.1.2; have := dmax.1.2; omega
        -- Every element of `B₁ \ {bmax}` and `B₃ \ {dmax}` is `< a_{k-1} < u`!
        have hrest_lt : ∀ w : Fin (4 * k), w ≠ bmax.1 → w ≠ dmax.1 → w < u := by
          intro w hwb hwd
          rcases hz4 (col w) with hc0 | hc1 | hc2 | hc3
          · exact h02_le_u w (Or.inl hc0)
          · let i := ((colorClass col 1).orderIsoOfFin (hc 1)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩⟩
            have hi_lt : i.1 + 1 < k := by
              have hne : i ≠ ⟨k - 1, by omega⟩ := fun h => hwb (by
                have : w = ((colorClass col 1).orderIsoOfFin (hc 1) i).1 := by simp [i]
                rw [this, h])
              have : i.1 ≠ k - 1 := fun h => hne (Fin.ext h); omega
            have hw_eq : w = ((colorClass col 1).orderIsoOfFin (hc 1) i).1 := by simp [i]
            have hlt_a := h01.2 i hi_lt
            have ha0 : col ((colorClass col 0).orderIsoOfFin (hc 0) ⟨i.1 + 1, hi_lt⟩).1 = 0 :=
              (Finset.mem_filter.mp ((colorClass col 0).orderIsoOfFin (hc 0) ⟨i.1 + 1, hi_lt⟩).2).2
            rw [hw_eq]; exact lt_trans hlt_a (h02_le_u _ (Or.inl ha0))
          · exact h02_le_u w (Or.inr hc2)
          · let i := ((colorClass col 3).orderIsoOfFin (hc 3)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3⟩⟩
            have hi_lt : i.1 + 1 < k := by
              have hne : i ≠ ⟨k - 1, by omega⟩ := fun h => hwd (by
                have : w = ((colorClass col 3).orderIsoOfFin (hc 3) i).1 := by simp [i]
                rw [this, h])
              have : i.1 ≠ k - 1 := fun h => hne (Fin.ext h); omega
            have hw_eq : w = ((colorClass col 3).orderIsoOfFin (hc 3) i).1 := by simp [i]
            have hlt_a := h03.2 i hi_lt
            have ha0 : col ((colorClass col 0).orderIsoOfFin (hc 0) ⟨i.1 + 1, hi_lt⟩).1 = 0 :=
              (Finset.mem_filter.mp ((colorClass col 0).orderIsoOfFin (hc 0) ⟨i.1 + 1, hi_lt⟩).2).2
            rw [hw_eq]; exact lt_trans hlt_a (h02_le_u _ (Or.inl ha0))
        have huv_set : (u = bmax.1 ∧ v = dmax.1) ∨ (u = dmax.1 ∧ v = bmax.1) := by
          have hu : u = bmax.1 ∨ u = dmax.1 := by
            by_contra h; push Not at h; exact lt_irrefl u (hrest_lt u h.1 h.2)
          have hv : v = bmax.1 ∨ v = dmax.1 := by
            by_contra h; push Not at h; have := hrest_lt v h.1 h.2; exact not_lt.mpr (by show u.1 ≤ v.1; omega) this
          have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact absurd (hu.trans hv.symm) huv_ne
          · exact Or.inl ⟨hu, hv⟩
          · exact Or.inr ⟨hu, hv⟩
          · exact absurd (hu.trans hv.symm) huv_ne
        have hcol_b : col bmax.1 = 1 := (Finset.mem_filter.mp bmax.2).2
        have hcol_d : col dmax.1 = 3 := (Finset.mem_filter.mp dmax.2).2
        refine ⟨?_, ?_⟩
        · rcases huv_set with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]; exact Or.inl ⟨hcol_b, hcol_d⟩
          · rw [hu, hv]; exact Or.inr ⟨hcol_d, hcol_b⟩
        · intro h1ne h3ne
          have hmin1_le : (colorClass col 1).min' h1ne ≤ ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).1 :=
            Finset.min'_le _ _ ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).2
          have hmin3_le : (colorClass col 3).min' h3ne ≤ ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).1 :=
            Finset.min'_le _ _ ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).2
          have hb0_ne : ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).1 ≠ bmax.1 := by
            intro h; have := congrArg Fin.val (((colorClass col 1).orderIsoOfFin (hc 1)).injective (Subtype.ext h))
            dsimp only at this; omega
          have hb0_ned : ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).1 ≠ dmax.1 := fun h =>
            Finset.disjoint_left.mp (hdisj_col col 1 3 (by decide))
              ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).2 (h ▸ dmax.2)
          have hd0_ne : ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).1 ≠ dmax.1 := by
            intro h; have := congrArg Fin.val (((colorClass col 3).orderIsoOfFin (hc 3)).injective (Subtype.ext h))
            dsimp only at this; omega
          have hd0_neb : ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).1 ≠ bmax.1 := fun h =>
            Finset.disjoint_left.mp (hdisj_col col 3 1 (by decide))
              ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).2 (h ▸ bmax.2)
          exact ⟨lt_of_le_of_lt hmin1_le (hrest_lt _ hb0_ne hb0_ned),
                 lt_of_le_of_lt hmin3_le (hrest_lt _ hd0_neb hd0_ne)⟩
      have hT2_swap_det : ∀ col ∈ S2, prod4Det T (topSwap u v col) bT2 = 1 := by
        intro col hcol
        have hcan := (Finset.mem_filter.mp hcol).1
        have hord := (Finset.mem_filter.mp hcan).1
        have hord' := htopSwap_ord u v col hord
        rcases hT2_top col hcol with ⟨huv_col, _⟩
        rw [hT2_iff _ hord']
        have h1 := (hT2_iff col hord).mp (Finset.mem_filter.mp hcol).2
        have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
        have hcol0_eq : colorClass (topSwap u v col) 0 = colorClass col 0 := by
          ext w; simp only [colorClass, topSwap, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hwu : w = u
          · subst hwu; rw [Equiv.swap_apply_left]; rcases huv_col with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb, hz01.symm, hz03.symm]
          · by_cases hwv : w = v
            · subst hwv; rw [Equiv.swap_apply_right]; rcases huv_col with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb, hz01.symm, hz03.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]
        have hcol2_eq : colorClass (topSwap u v col) 2 = colorClass col 2 := by
          ext w; simp only [colorClass, topSwap, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hwu : w = u
          · subst hwu; rw [Equiv.swap_apply_left]; rcases huv_col with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb, hz12, hz23.symm]
          · by_cases hwv : w = v
            · subst hwv; rw [Equiv.swap_apply_right]; rcases huv_col with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb, hz12, hz23.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]
        rw [hcol0_eq, hcol2_eq]
        have hu_not0 : u ∉ colorClass col 0 := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases huv_col with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hz01.symm, hz03.symm]
        have hv_not0 : v ∉ colorClass col 0 := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases huv_col with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, hz01.symm, hz03.symm]
        have hu_not2 : u ∉ colorClass col 2 := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases huv_col with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hz12, hz23.symm]
        have hv_not2 : v ∉ colorClass col 2 := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases huv_col with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, hz12, hz23.symm]
        rcases huv_col with ⟨hu1, hv3⟩ | ⟨hu3, hv1⟩
        · have hB1 : colorClass (topSwap u v col) 1 = ((colorClass col 1).erase u) ∪ {v} := by
            ext w; simp only [colorClass, topSwap, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp [hv3, huv_ne, hz13.symm]
            · by_cases hwv : w = v
              · subst hwv; simp [hu1]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]
          have hB3 : colorClass col 3 = ((colorClass (topSwap u v col) 3).erase u) ∪ {v} := by
            ext w; simp only [colorClass, topSwap, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp [hu1, huv_ne, hz13]
            · by_cases hwv : w = v
              · subst hwv; simp [hv3]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]
          have hu_in1 : u ∈ colorClass col 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩
          have hv_not1 : v ∉ colorClass col 1 := by simp [colorClass, hv3, hz13.symm]
          have hu_in3' : u ∈ colorClass (topSwap u v col) 3 := by simp [colorClass, topSwap, hv3]
          have hv_not3' : v ∉ colorClass (topSwap u v col) 3 := by simp [colorClass, topSwap, hu1, hz13]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hB1, htopSwap_det u v huv_adj _ _ hu_in1 hv_not1 hu_not0 hv_not0]; exact h1.1
          · rw [hB1, htopSwap_det u v huv_adj _ _ hu_in1 hv_not1 hu_not2 hv_not2]; exact h1.2.1
          · rw [← htopSwap_det u v huv_adj _ _ hu_in3' hv_not3' hu_not2 hv_not2, ← hB3]; exact h1.2.2.1
          · rw [← htopSwap_det u v huv_adj _ _ hu_in3' hv_not3' hu_not0 hv_not0, ← hB3]; exact h1.2.2.2
        · have hB3 : colorClass (topSwap u v col) 3 = ((colorClass col 3).erase u) ∪ {v} := by
            ext w; simp only [colorClass, topSwap, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp [hv1, huv_ne, hz13]
            · by_cases hwv : w = v
              · subst hwv; simp [hu3]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]
          have hB1 : colorClass col 1 = ((colorClass (topSwap u v col) 1).erase u) ∪ {v} := by
            ext w; simp only [colorClass, topSwap, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp [hu3, huv_ne, hz13.symm]
            · by_cases hwv : w = v
              · subst hwv; simp [hv1]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]
          have hu_in3 : u ∈ colorClass col 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩
          have hv_not3 : v ∉ colorClass col 3 := by simp [colorClass, hv1, hz13]
          have hu_in1' : u ∈ colorClass (topSwap u v col) 1 := by simp [colorClass, topSwap, hv1]
          have hv_not1' : v ∉ colorClass (topSwap u v col) 1 := by simp [colorClass, topSwap, hu3, hz13.symm]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [← htopSwap_det u v huv_adj _ _ hu_in1' hv_not1' hu_not0 hv_not0, ← hB1]; exact h1.1
          · rw [← htopSwap_det u v huv_adj _ _ hu_in1' hv_not1' hu_not2 hv_not2, ← hB1]; exact h1.2.1
          · rw [hB3, htopSwap_det u v huv_adj _ _ hu_in3 hv_not3 hu_not2 hv_not2]; exact h1.2.2.1
          · rw [hB3, htopSwap_det u v huv_adj _ _ hu_in3 hv_not3 hu_not0 hv_not0]; exact h1.2.2.2
      refine sum_finset_eq_zero_of_fpf_inv S2 (fun col => prod4Det T col bT2) (topSwap u v) ?_ ?_ ?_ ?_
      · intro col hcol
        have hcan := (Finset.mem_filter.mp hcol).1
        have hord := (Finset.mem_filter.mp hcan).1
        have h0 := (Finset.mem_filter.mp hcan).2.1
        rcases (Finset.mem_filter.mp hcan).2.2 with ⟨h1ne, h3ne, hlt13⟩
        rcases hT2_top col hcol with ⟨_, hmins_lt⟩
        have hord' := htopSwap_ord u v col hord
        have h0' : topSwap u v col ⟨0, by omega⟩ = 0 := by
          have h0u : (⟨0, by omega⟩ : Fin (4 * k)) ≠ u := fun h => by have := congrArg Fin.val h; dsimp only [u] at this; omega
          have h0v : (⟨0, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [v] at this; omega
          simp [topSwap, Equiv.swap_apply_of_ne_of_ne h0u h0v, h0]
        have hmin_pres : ∀ (c : ZMod 4) (hne : (colorClass col c).Nonempty) (hne' : (colorClass (topSwap u v col) c).Nonempty),
            (colorClass col c).min' hne < u →
            (colorClass (topSwap u v col) c).min' hne' = (colorClass col c).min' hne := by
          intro c hne hne' hlt_u
          set m := (colorClass col c).min' hne
          have hmu : m ≠ u := ne_of_lt hlt_u
          have hmv : m ≠ v := ne_of_lt (lt_trans hlt_u (by show u.1 < v.1; omega))
          have hm_in' : m ∈ colorClass (topSwap u v col) c := by
            simp only [colorClass, topSwap, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.swap_apply_of_ne_of_ne hmu hmv]
            exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          apply le_antisymm (Finset.min'_le _ _ hm_in')
          have hle_m : (colorClass (topSwap u v col) c).min' hne' ≤ m := Finset.min'_le _ _ hm_in'
          set m' := (colorClass (topSwap u v col) c).min' hne'
          have hm'u : m' ≠ u := ne_of_lt (lt_of_le_of_lt hle_m hlt_u)
          have hm'v : m' ≠ v := ne_of_lt (lt_trans (lt_of_le_of_lt hle_m hlt_u) (by show u.1 < v.1; omega))
          have hm'_in : m' ∈ colorClass col c := by
            have hmem_m' : col (Equiv.swap u v m') = c := (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2
            rw [Equiv.swap_apply_of_ne_of_ne hm'u hm'v] at hmem_m'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_m'⟩
          exact Finset.min'_le _ _ hm'_in
        have hcan' : topSwap u v col ∈ can4Part hk := by
          simp only [can4Part, Finset.mem_filter]
          have h1ne' := colorClass_nonempty hk hord' 1
          have h3ne' := colorClass_nonempty hk hord' 3
          refine ⟨hord', h0', h1ne', h3ne', ?_⟩
          rw [hmin_pres 1 h1ne h1ne' (hmins_lt h1ne h3ne).1,
              hmin_pres 3 h3ne h3ne' (hmins_lt h1ne h3ne).2]
          exact hlt13
        exact Finset.mem_filter.mpr ⟨hcan', hT2_swap_det col hcol⟩
      · intro col _; funext w; simp [topSwap]
      · intro col hcol hEq
        have hu := congrFun hEq u; simp only [topSwap, Equiv.swap_apply_left] at hu
        rcases (hT2_top col hcol).1 with ⟨h1, h3⟩ | ⟨h3, h1⟩
        · rw [h1, h3] at hu; revert hu; decide
        · rw [h1, h3] at hu; revert hu; decide
      · intro col hcol
        exact (hT2_swap_det col hcol).trans (Finset.mem_filter.mp hcol).2.symm
    -- Part 2 (`k ≥ 2`): `∑ col ∈ can4Part hk, prod4Det T col bT3 = 0` via swapping `u = 4*k - 3, v = 4*k - 2`!
    have hT3_zero : (∑ col ∈ can4Part hk, prod4Det T col bT3) = 0 := by
      let S3 := (can4Part hk).filter (fun col => prod4Det T col bT3 = 1)
      rw [← Finset.sum_filter_of_ne (p := fun col => prod4Det T col bT3 = 1)
        (fun col _ hne => by generalize prod4Det T col bT3 = z at hne ⊢; revert z hne; decide)]
      let u : Fin (4 * k) := ⟨4 * k - 3, by omega⟩
      let v : Fin (4 * k) := ⟨4 * k - 2, by omega⟩
      let top : Fin (4 * k) := ⟨4 * k - 1, by omega⟩
      have huv_adj : u.1 + 1 = v.1 := by dsimp only [u, v]; omega
      have hT3_top : ∀ col ∈ S3,
          col top = 2 ∧
          ((col u = 1 ∧ col v = 3) ∨ (col u = 3 ∧ col v = 1)) ∧
          ∀ (h1 : (colorClass col 1).Nonempty) (h3 : (colorClass col 3).Nonempty),
            (colorClass col 1).min' h1 < u ∧ (colorClass col 3).min' h3 < u := by
        intro col hcol
        have hcan := (Finset.mem_filter.mp hcol).1
        have hord := (Finset.mem_filter.mp hcan).1
        have h1 := (hT3_iff col hord).mp (Finset.mem_filter.mp hcol).2
        have hc := mem_ord4Part.mp hord
        have h01 := (blockDet_trans_eq_one_iff _ _ (hc 0) (hc 1) (hdisj_col col 0 1 (by decide))).mp h1.1
        have h12 := (blockDet_trans_eq_one_iff _ _ (hc 1) (hc 2) (hdisj_col col 1 2 (by decide))).mp h1.2.1
        have h32 := (blockDet_trans_eq_one_iff _ _ (hc 3) (hc 2) (hdisj_col col 3 2 (by decide))).mp h1.2.2.1
        have h03 := (blockDet_trans_eq_one_iff _ _ (hc 0) (hc 3) (hdisj_col col 0 3 (by decide))).mp h1.2.2.2
        let bmax := (colorClass col 1).orderIsoOfFin (hc 1) ⟨k - 1, by omega⟩
        let cmax := (colorClass col 2).orderIsoOfFin (hc 2) ⟨k - 1, by omega⟩
        let dmax := (colorClass col 3).orderIsoOfFin (hc 3) ⟨k - 1, by omega⟩
        -- Every `w ≠ cmax` is `< cmax`! Hence `cmax = top`!
        have hcmax_top : cmax.1 = top := by
          have hall_lt : ∀ w : Fin (4 * k), w ≤ cmax.1 := by
            intro w
            rcases hz4 (col w) with hc0 | hc1 | hc2 | hc3
            · let i := ((colorClass col 0).orderIsoOfFin (hc 0)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
              have hw : w = ((colorClass col 0).orderIsoOfFin (hc 0) i).1 := by simp [i]
              rw [hw]
              have hi_le : i ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
              exact le_of_lt (lt_trans (h01.1 i) (lt_of_lt_of_le (h12.1 i) ((colorClass col 2).orderIsoOfFin (hc 2) |>.strictMono.monotone hi_le)))
            · let i := ((colorClass col 1).orderIsoOfFin (hc 1)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩⟩
              have hw : w = ((colorClass col 1).orderIsoOfFin (hc 1) i).1 := by simp [i]
              rw [hw]
              have hi_le : i ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
              exact le_of_lt (lt_of_lt_of_le (h12.1 i) ((colorClass col 2).orderIsoOfFin (hc 2) |>.strictMono.monotone hi_le))
            · let i := ((colorClass col 2).orderIsoOfFin (hc 2)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩⟩
              have hw : w = ((colorClass col 2).orderIsoOfFin (hc 2) i).1 := by simp [i]
              rw [hw]
              exact (colorClass col 2).orderIsoOfFin (hc 2) |>.strictMono.monotone (by simp [Fin.le_def]; omega)
            · let i := ((colorClass col 3).orderIsoOfFin (hc 3)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3⟩⟩
              have hw : w = ((colorClass col 3).orderIsoOfFin (hc 3) i).1 := by simp [i]
              rw [hw]
              have hi_le : i ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
              exact le_of_lt (lt_of_lt_of_le (h32.1 i) ((colorClass col 2).orderIsoOfFin (hc 2) |>.strictMono.monotone hi_le))
          have h1 := hall_lt top
          have h2 : cmax.1.1 ≤ top.1 := by dsimp only [top]; have := cmax.1.2; omega
          exact Fin.ext (le_antisymm h2 h1)
        have hcol_top : col top = 2 := by rw [← hcmax_top]; exact (Finset.mem_filter.mp cmax.2).2
        have hbd_ne : bmax.1 ≠ dmax.1 := fun h =>
          Finset.disjoint_left.mp (hdisj_col col 1 3 (by decide)) bmax.2 (h ▸ dmax.2)
        have hb_lt_top : bmax.1 < top := by rw [← hcmax_top]; exact h12.1 ⟨k - 1, by omega⟩
        have hd_lt_top : dmax.1 < top := by rw [← hcmax_top]; exact h32.1 ⟨k - 1, by omega⟩
        -- Every `w ∉ {bmax, dmax, top}` is strictly `< bmax` AND strictly `< dmax` (hence `< u`)!
        have hrest_lt : ∀ w : Fin (4 * k), w ≠ bmax.1 → w ≠ dmax.1 → w ≠ top → w < u := by
          intro w hwb hwd hwt
          have hlt_bd : w < bmax.1 ∧ w < dmax.1 := by
            rcases hz4 (col w) with hc0 | hc1 | hc2 | hc3
            · let i := ((colorClass col 0).orderIsoOfFin (hc 0)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
              have hw : w = ((colorClass col 0).orderIsoOfFin (hc 0) i).1 := by simp [i]
              rw [hw]
              have hi_le : i ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
              exact ⟨lt_of_lt_of_le (h01.1 i) ((colorClass col 1).orderIsoOfFin (hc 1) |>.strictMono.monotone hi_le),
                     lt_of_lt_of_le (h03.1 i) ((colorClass col 3).orderIsoOfFin (hc 3) |>.strictMono.monotone hi_le)⟩
            · let i := ((colorClass col 1).orderIsoOfFin (hc 1)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩⟩
              have hi_lt : i.1 + 1 < k := by
                have hne : i ≠ ⟨k - 1, by omega⟩ := fun h => hwb (by
                  have : w = ((colorClass col 1).orderIsoOfFin (hc 1) i).1 := by simp [i]
                  rw [this, h])
                have : i.1 ≠ k - 1 := fun h => hne (Fin.ext h); omega
              have hw : w = ((colorClass col 1).orderIsoOfFin (hc 1) i).1 := by simp [i]
              rw [hw]
              have hlt_c := h12.1 i
              have hi1_le : (⟨i.1 + 1, hi_lt⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
              exact ⟨lt_of_lt_of_le (lt_trans hlt_c (h12.2 i hi_lt)) ((colorClass col 1).orderIsoOfFin (hc 1) |>.strictMono.monotone hi1_le),
                     lt_of_lt_of_le (lt_trans hlt_c (h32.2 i hi_lt)) ((colorClass col 3).orderIsoOfFin (hc 3) |>.strictMono.monotone hi1_le)⟩
            · let i := ((colorClass col 2).orderIsoOfFin (hc 2)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩⟩
              have hi_lt : i.1 + 1 < k := by
                have hne : i ≠ ⟨k - 1, by omega⟩ := fun h => hwt (by
                  have : w = ((colorClass col 2).orderIsoOfFin (hc 2) i).1 := by simp [i]
                  rw [this, h, hcmax_top])
                have : i.1 ≠ k - 1 := fun h => hne (Fin.ext h); omega
              have hw : w = ((colorClass col 2).orderIsoOfFin (hc 2) i).1 := by simp [i]
              rw [hw]
              have hi1_le : (⟨i.1 + 1, hi_lt⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
              exact ⟨lt_of_lt_of_le (h12.2 i hi_lt) ((colorClass col 1).orderIsoOfFin (hc 1) |>.strictMono.monotone hi1_le),
                     lt_of_lt_of_le (h32.2 i hi_lt) ((colorClass col 3).orderIsoOfFin (hc 3) |>.strictMono.monotone hi1_le)⟩
            · let i := ((colorClass col 3).orderIsoOfFin (hc 3)).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3⟩⟩
              have hi_lt : i.1 + 1 < k := by
                have hne : i ≠ ⟨k - 1, by omega⟩ := fun h => hwd (by
                  have : w = ((colorClass col 3).orderIsoOfFin (hc 3) i).1 := by simp [i]
                  rw [this, h])
                have : i.1 ≠ k - 1 := fun h => hne (Fin.ext h); omega
              have hw : w = ((colorClass col 3).orderIsoOfFin (hc 3) i).1 := by simp [i]
              rw [hw]
              have hlt_c := h32.1 i
              have hi1_le : (⟨i.1 + 1, hi_lt⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ := by simp [Fin.le_def]; omega
              exact ⟨lt_of_lt_of_le (lt_trans hlt_c (h12.2 i hi_lt)) ((colorClass col 1).orderIsoOfFin (hc 1) |>.strictMono.monotone hi1_le),
                     lt_of_lt_of_le (lt_trans hlt_c (h32.2 i hi_lt)) ((colorClass col 3).orderIsoOfFin (hc 3) |>.strictMono.monotone hi1_le)⟩
          show w.1 < 4 * k - 3
          have : bmax.1.1 ≠ dmax.1.1 := fun h => hbd_ne (Fin.ext h)
          have : bmax.1.1 < 4 * k - 1 := hb_lt_top
          have : dmax.1.1 < 4 * k - 1 := hd_lt_top
          have := hlt_bd.1; have := hlt_bd.2; omega
        have huv_set : (u = bmax.1 ∧ v = dmax.1) ∨ (u = dmax.1 ∧ v = bmax.1) := by
          have hut : u ≠ top := fun h => by have := congrArg Fin.val h; dsimp only [u, top] at this; omega
          have hvt : v ≠ top := fun h => by have := congrArg Fin.val h; dsimp only [v, top] at this; omega
          have hu : u = bmax.1 ∨ u = dmax.1 := by
            by_contra h; push Not at h; exact lt_irrefl u (hrest_lt u h.1 h.2 hut)
          have hv : v = bmax.1 ∨ v = dmax.1 := by
            by_contra h; push Not at h; have := hrest_lt v h.1 h.2 hvt; exact not_lt.mpr (by show u.1 ≤ v.1; omega) this
          have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact absurd (hu.trans hv.symm) huv_ne
          · exact Or.inl ⟨hu, hv⟩
          · exact Or.inr ⟨hu, hv⟩
          · exact absurd (hu.trans hv.symm) huv_ne
        have hcol_b : col bmax.1 = 1 := (Finset.mem_filter.mp bmax.2).2
        have hcol_d : col dmax.1 = 3 := (Finset.mem_filter.mp dmax.2).2
        refine ⟨hcol_top, ?_, ?_⟩
        · rcases huv_set with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]; exact Or.inl ⟨hcol_b, hcol_d⟩
          · rw [hu, hv]; exact Or.inr ⟨hcol_d, hcol_b⟩
        · intro h1ne h3ne
          have hmin1_le : (colorClass col 1).min' h1ne ≤ ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).1 :=
            Finset.min'_le _ _ ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).2
          have hmin3_le : (colorClass col 3).min' h3ne ≤ ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).1 :=
            Finset.min'_le _ _ ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).2
          have hb0_ne : ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).1 ≠ bmax.1 := by
            intro h; have := congrArg Fin.val (((colorClass col 1).orderIsoOfFin (hc 1)).injective (Subtype.ext h))
            dsimp only at this; omega
          have hb0_ned : ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).1 ≠ dmax.1 := fun h =>
            Finset.disjoint_left.mp (hdisj_col col 1 3 (by decide))
              ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).2 (h ▸ dmax.2)
          have hb0_net : ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).1 ≠ top := fun h =>
            Finset.disjoint_left.mp (hdisj_col col 1 2 (by decide))
              ((colorClass col 1).orderIsoOfFin (hc 1) ⟨0, by omega⟩).2 (by rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_top⟩)
          have hd0_ne : ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).1 ≠ dmax.1 := by
            intro h; have := congrArg Fin.val (((colorClass col 3).orderIsoOfFin (hc 3)).injective (Subtype.ext h))
            dsimp only at this; omega
          have hd0_neb : ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).1 ≠ bmax.1 := fun h =>
            Finset.disjoint_left.mp (hdisj_col col 3 1 (by decide))
              ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).2 (h ▸ bmax.2)
          have hd0_net : ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).1 ≠ top := fun h =>
            Finset.disjoint_left.mp (hdisj_col col 3 2 (by decide))
              ((colorClass col 3).orderIsoOfFin (hc 3) ⟨0, by omega⟩).2 (by rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_top⟩)
          exact ⟨lt_of_le_of_lt hmin1_le (hrest_lt _ hb0_ne hb0_ned hb0_net),
                 lt_of_le_of_lt hmin3_le (hrest_lt _ hd0_neb hd0_ne hd0_net)⟩
      have hT3_swap_det : ∀ col ∈ S3, prod4Det T (topSwap u v col) bT3 = 1 := by
        intro col hcol
        have hcan := (Finset.mem_filter.mp hcol).1
        have hord := (Finset.mem_filter.mp hcan).1
        have hord' := htopSwap_ord u v col hord
        rcases hT3_top col hcol with ⟨_, huv_col, _⟩
        rw [hT3_iff _ hord']
        have h1 := (hT3_iff col hord).mp (Finset.mem_filter.mp hcol).2
        have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
        have hcol0_eq : colorClass (topSwap u v col) 0 = colorClass col 0 := by
          ext w; simp only [colorClass, topSwap, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hwu : w = u
          · subst hwu; rw [Equiv.swap_apply_left]; rcases huv_col with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb, hz01.symm, hz03.symm]
          · by_cases hwv : w = v
            · subst hwv; rw [Equiv.swap_apply_right]; rcases huv_col with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb, hz01.symm, hz03.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]
        have hcol2_eq : colorClass (topSwap u v col) 2 = colorClass col 2 := by
          ext w; simp only [colorClass, topSwap, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hwu : w = u
          · subst hwu; rw [Equiv.swap_apply_left]; rcases huv_col with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb, hz12, hz23.symm]
          · by_cases hwv : w = v
            · subst hwv; rw [Equiv.swap_apply_right]; rcases huv_col with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb, hz12, hz23.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]
        rw [hcol0_eq, hcol2_eq]
        have hu_not0 : u ∉ colorClass col 0 := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases huv_col with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hz01.symm, hz03.symm]
        have hv_not0 : v ∉ colorClass col 0 := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases huv_col with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, hz01.symm, hz03.symm]
        have hu_not2 : u ∉ colorClass col 2 := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases huv_col with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hz12, hz23.symm]
        have hv_not2 : v ∉ colorClass col 2 := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases huv_col with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, hz12, hz23.symm]
        rcases huv_col with ⟨hu1, hv3⟩ | ⟨hu3, hv1⟩
        · have hB1 : colorClass (topSwap u v col) 1 = ((colorClass col 1).erase u) ∪ {v} := by
            ext w; simp only [colorClass, topSwap, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp [hv3, huv_ne, hz13.symm]
            · by_cases hwv : w = v
              · subst hwv; simp [hu1]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]
          have hB3 : colorClass col 3 = ((colorClass (topSwap u v col) 3).erase u) ∪ {v} := by
            ext w; simp only [colorClass, topSwap, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp [hu1, huv_ne, hz13]
            · by_cases hwv : w = v
              · subst hwv; simp [hv3]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hB1, htopSwap_det u v huv_adj _ _ (by simp [colorClass, hu1]) (by simp [colorClass, hv3, hz13.symm]) hu_not0 hv_not0]; exact h1.1
          · rw [hB1, htopSwap_det_left u v huv_adj _ _ (by simp [colorClass, hu1]) (by simp [colorClass, hv3, hz13.symm]) hu_not2 hv_not2]; exact h1.2.1
          · rw [← htopSwap_det_left u v huv_adj _ _ (by simp [colorClass, topSwap, hv3]) (by simp [colorClass, topSwap, hu1, hz13]) hu_not2 hv_not2, ← hB3]; exact h1.2.2.1
          · rw [← htopSwap_det u v huv_adj _ _ (by simp [colorClass, topSwap, hv3]) (by simp [colorClass, topSwap, hu1, hz13]) hu_not0 hv_not0, ← hB3]; exact h1.2.2.2
        · have hB3 : colorClass (topSwap u v col) 3 = ((colorClass col 3).erase u) ∪ {v} := by
            ext w; simp only [colorClass, topSwap, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp [hv1, huv_ne, hz13]
            · by_cases hwv : w = v
              · subst hwv; simp [hu3]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]
          have hB1 : colorClass col 1 = ((colorClass (topSwap u v col) 1).erase u) ∪ {v} := by
            ext w; simp only [colorClass, topSwap, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp [hu3, huv_ne, hz13.symm]
            · by_cases hwv : w = v
              · subst hwv; simp [hv1]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [← htopSwap_det u v huv_adj _ _ (by simp [colorClass, topSwap, hv1]) (by simp [colorClass, topSwap, hu3, hz13.symm]) hu_not0 hv_not0, ← hB1]; exact h1.1
          · rw [← htopSwap_det_left u v huv_adj _ _ (by simp [colorClass, topSwap, hv1]) (by simp [colorClass, topSwap, hu3, hz13.symm]) hu_not2 hv_not2, ← hB1]; exact h1.2.1
          · rw [hB3, htopSwap_det_left u v huv_adj _ _ (by simp [colorClass, hu3]) (by simp [colorClass, hv1, hz13]) hu_not2 hv_not2]; exact h1.2.2.1
          · rw [hB3, htopSwap_det u v huv_adj _ _ (by simp [colorClass, hu3]) (by simp [colorClass, hv1, hz13]) hu_not0 hv_not0]; exact h1.2.2.2
      refine sum_finset_eq_zero_of_fpf_inv S3 (fun col => prod4Det T col bT3) (topSwap u v) ?_ ?_ ?_ ?_
      · intro col hcol
        have hcan := (Finset.mem_filter.mp hcol).1
        have hord := (Finset.mem_filter.mp hcan).1
        have h0 := (Finset.mem_filter.mp hcan).2.1
        rcases (Finset.mem_filter.mp hcan).2.2 with ⟨h1ne, h3ne, hlt13⟩
        rcases hT3_top col hcol with ⟨_, _, hmins_lt⟩
        have hord' := htopSwap_ord u v col hord
        have h0' : topSwap u v col ⟨0, by omega⟩ = 0 := by
          have h0u : (⟨0, by omega⟩ : Fin (4 * k)) ≠ u := fun h => by have := congrArg Fin.val h; dsimp only [u] at this; omega
          have h0v : (⟨0, by omega⟩ : Fin (4 * k)) ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [v] at this; omega
          simp [topSwap, Equiv.swap_apply_of_ne_of_ne h0u h0v, h0]
        have hmin_pres : ∀ (c : ZMod 4) (hne : (colorClass col c).Nonempty) (hne' : (colorClass (topSwap u v col) c).Nonempty),
            (colorClass col c).min' hne < u →
            (colorClass (topSwap u v col) c).min' hne' = (colorClass col c).min' hne := by
          intro c hne hne' hlt_u
          set m := (colorClass col c).min' hne
          have hmu : m ≠ u := ne_of_lt hlt_u
          have hmv : m ≠ v := ne_of_lt (lt_trans hlt_u (by show u.1 < v.1; omega))
          have hm_in' : m ∈ colorClass (topSwap u v col) c := by
            simp only [colorClass, topSwap, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.swap_apply_of_ne_of_ne hmu hmv]
            exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          apply le_antisymm (Finset.min'_le _ _ hm_in')
          have hle_m : (colorClass (topSwap u v col) c).min' hne' ≤ m := Finset.min'_le _ _ hm_in'
          set m' := (colorClass (topSwap u v col) c).min' hne'
          have hm'u : m' ≠ u := ne_of_lt (lt_of_le_of_lt hle_m hlt_u)
          have hm'v : m' ≠ v := ne_of_lt (lt_trans (lt_of_le_of_lt hle_m hlt_u) (by show u.1 < v.1; omega))
          have hm'_in : m' ∈ colorClass col c := by
            have hmem_m' : col (Equiv.swap u v m') = c := (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2
            rw [Equiv.swap_apply_of_ne_of_ne hm'u hm'v] at hmem_m'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_m'⟩
          exact Finset.min'_le _ _ hm'_in
        have hcan' : topSwap u v col ∈ can4Part hk := by
          simp only [can4Part, Finset.mem_filter]
          have h1ne' := colorClass_nonempty hk hord' 1
          have h3ne' := colorClass_nonempty hk hord' 3
          refine ⟨hord', h0', h1ne', h3ne', ?_⟩
          rw [hmin_pres 1 h1ne h1ne' (hmins_lt h1ne h3ne).1,
              hmin_pres 3 h3ne h3ne' (hmins_lt h1ne h3ne).2]
          exact hlt13
        exact Finset.mem_filter.mpr ⟨hcan', hT3_swap_det col hcol⟩
      · intro col _; funext w; simp [topSwap]
      · intro col hcol hEq
        have hu := congrFun hEq u; simp only [topSwap, Equiv.swap_apply_left] at hu
        rcases (hT3_top col hcol).2.1 with ⟨h1, h3⟩ | ⟨h3, h1⟩
        · rw [h1, h3] at hu; revert hu; decide
        · rw [h1, h3] at hu; revert hu; decide
      · intro col hcol
        exact (hT3_swap_det col hcol).trans (Finset.mem_filter.mp hcol).2.symm
    rw [hT2_zero, hT3_zero, add_zero]

/-- **Link 4 (`H_std hk T = 0` for EVERY `4k`-vertex tournament `T`):**
Induction on the number of backward arcs `(i < j, T.adj i j = 0)` using `Hstd_flip_arc` and
the base case `H_std hk (transTour (4*k)) = T_even hk (transTour (4*k)) = 0`. -/
theorem Hstd_eq_zero {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) :
    H_std hk T = 0 := by
  let badPairs (S : Tournament (Fin (4 * k))) : Finset (Fin (4 * k) × Fin (4 * k)) :=
    Finset.univ.filter (fun p => p.1.1 < p.2.1 ∧ S.adj p.1 p.2 = 0)
  suffices h : ∀ m : ℕ, ∀ S : Tournament (Fin (4 * k)), (badPairs S).card = m → H_std hk S = 0 by
    exact h (badPairs T).card T rfl
  intro m
  induction m with
  | zero =>
    intro S h0
    have heq : S = transTour (4 * k) := by
      cases S with
      | mk adj irrefl complete =>
        congr 1; funext u v
        by_cases huv : u = v
        · subst huv; simp [irrefl]
        · by_cases hlt : u.1 < v.1
          · have hnot : (u, v) ∉ badPairs ⟨adj, irrefl, complete⟩ := by
              rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty _
            simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, hlt, true_and] at hnot
            have h1 : adj u v = 1 := by generalize adj u v = z at hnot ⊢; revert z hnot; decide
            simp [hlt, h1]
          · have hgt : v.1 < u.1 := by have : u.1 ≠ v.1 := fun h => huv (Fin.ext h); omega
            have hnot : (v, u) ∉ badPairs ⟨adj, irrefl, complete⟩ := by
              rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty _
            simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, hgt, true_and] at hnot
            have h1 : adj v u = 1 := by generalize adj v u = z at hnot ⊢; revert z hnot; decide
            have hc := complete u v huv; rw [h1] at hc
            have h0' : adj u v = 0 := by generalize adj u v = z at hc ⊢; revert z hc; decide
            simp [hlt, h0']
    rw [heq, ← Teven_eq_Hstd hk, Teven_trans_eq_zero hk]
  | succ m ih =>
    intro S hcard
    have hne : (badPairs S).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨⟨a, b⟩, hab_mem⟩
    have hab_p := (Finset.mem_filter.mp hab_mem).2
    have hab : a ≠ b := fun h => by rw [h] at hab_p; exact lt_irrefl _ hab_p.1
    let S' : Tournament (Fin (4 * k)) :=
      { adj := fun u v =>
          if u = a ∧ v = b then 1
          else if u = b ∧ v = a then 0
          else S.adj u v
        irrefl := fun v => by
          split_ifs with h1 h2
          · exact absurd (h1.1.symm.trans h1.2) hab
          · rfl
          · exact S.irrefl v
        complete := fun u v huv => by
          by_cases h1 : u = a ∧ v = b
          · rcases h1 with ⟨rfl, rfl⟩; simp [hab.symm]
          · by_cases h2 : u = b ∧ v = a
            · rcases h2 with ⟨rfl, rfl⟩; simp [hab]
            · have h1' : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
              have h2' : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
              simp [h1, h2, h1', h2', S.complete u v huv] }
    have hcard' : (badPairs S').card = m := by
      have herase : badPairs S' = (badPairs S).erase (a, b) := by
        ext ⟨u, v⟩
        simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S']
        by_cases h1 : u = a ∧ v = b
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · by_cases h2 : u = b ∧ v = a
          · rcases h2 with ⟨rfl, rfl⟩
            have hlt_ab : v.1 < u.1 := hab_p.1
            have hnot : ¬ u.1 < v.1 := by omega
            simp [hnot]
          · simp [h1, h2, Prod.ext_iff]
      rw [herase, Finset.card_erase_of_mem hab_mem, hcard]; omega
    have hflip_eq : H_std hk S' = H_std hk S :=
      Hstd_flip_arc hk S S' a b hab
        (fun u v h1 h2 => by
          have ha : ¬ (u = a ∧ v = b) := by tauto
          have hb : ¬ (u = b ∧ v = a) := by tauto
          simp [S', ha, hb])
        (by simp [S', hab_p.2])
    rw [← hflip_eq]
    exact ih S' hcard'

/-! ### 6. Headline Theorems: Theorem 1.12 & Unconditional Theorem 1.14(2) -/

/-- **Theorem 1.12 (The `g`-4-Cycle Parity Theorem over `𝔽₂`, ALL `k ≥ 1`, 100% Pure Math):**
For EVERY integer `k ≥ 1` and EVERY tournament `T` on `4k` vertices, the number `F_k(T)` of
unordered `g`-4-cycles is **ODD** (and in particular, every `4k`-vertex tournament contains
at least one `g`-4-cycle). -/
theorem g4_cycle_parity_thm {k : ℕ} (hk : 1 ≤ k) (T : Tournament (Fin (4 * k))) :
    Odd (g4Cycles hk T).card ∧ (g4Cycles hk T).Nonempty := by
  have hmod : ((g4Cycles hk T).card : ZMod 2) = 1 := by
    rw [g4CycleCount_eq_Teven_add_T4 hk T, Teven_eq_Hstd hk T, Hstd_eq_zero hk T, T4_eq_one hk T, zero_add]
  have hodd : Odd (g4Cycles hk T).card := by
    rw [Nat.odd_iff]
    have hval := congrArg ZMod.val hmod
    simpa [ZMod.val_natCast, ZMod.val_one] using hval
  have hne : (g4Cycles hk T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; rw [h, Finset.card_empty] at hodd
    rcases hodd with ⟨q, hq⟩; omega
  exact ⟨hodd, hne⟩

/-- **Unconditional Theorem 1.14(2) (Non-Identical `g`-4-Cycle Theorem, ALL `k ≥ 2`):**
Plugs **Theorem 1.12** (`g4_cycle_parity_thm`) directly into **Theorem 1.14(1)**
(`non_identical_g4_cycles_odd` from `Paper2/G4CycleParity.lean`): for every `k ≥ 2` and every
`4k`-vertex tournament `T`, partitioning `g4Cycles hk T` into identical and non-identical
`g`-4-cycles (with each identical fiber bijecting with `basisPartitions` of a `k × 2k` matrix)
unconditionally yields an **ODD** number (`≥ 1`) of non-identical `g`-4-cycles! -/
theorem non_identical_g4_cycles_unconditional {β : Type*} [DecidableEq β]
    {k : ℕ} (hk : 2 ≤ k) (T : Tournament (Fin (4 * k)))
    (S_id S_nonid : Finset (Fin (4 * k) → ZMod 4))
    (hpart : S_id ∪ S_nonid = g4Cycles (by omega : 1 ≤ k) T)
    (hdisj : Disjoint S_id S_nonid)
    (fiber : (Fin (4 * k) → ZMod 4) → β) (groups : Finset β)
    (hmaps : ∀ x ∈ S_id, fiber x ∈ groups)
    (hM : ∀ g ∈ groups, ∃ M : Matrix (Fin k) (Fin (2 * k)) (ZMod 2),
      (S_id.filter (fun x => fiber x = g)).card = (basisPartitions (by omega : 1 ≤ k) M).card) :
    Even S_id.card ∧ Odd S_nonid.card ∧ S_nonid.Nonempty :=
  non_identical_g4_cycles_odd hk (g4Cycles (by omega : 1 ≤ k) T) S_id S_nonid
    hpart hdisj fiber groups hmaps hM (g4_cycle_parity_thm (by omega : 1 ≤ k) T).1

end Harborth.Paper2
