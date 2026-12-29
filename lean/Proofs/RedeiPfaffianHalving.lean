/-
Paper 2 — Theorem 6.1 & Lemma 3.2: Generalized Rédei–Pfaffian Halving Theorem
=============================================================================
Proves:
1. Rédei's Theorem (`redei_odd_hamPaths`): Every tournament on `m ≥ 1` vertices has an
   odd number of directed Hamiltonian paths (pure finite involution proof over `ZMod 2`).
2. Binary Lucas parity (`odd_choose_pow_two_sub_one`): `Nat.choose (2^r * k + (2^r - 1)) (2^r - 1)`
   is odd for all `r, k`, hence the number of unordered partitions of a `2^r * k`-set into
   `k` blocks of size `2^r` is odd (`odd_card_blockPartitions`).
3. Paper 2, Theorem 6.1(a) (`generalized_redei_pfaffian_halving`):
   For all `r ≥ 1`, `m = 2^r`, `k ≥ 1`, and every tournament `T` on `N = 2^r * k` vertices:
     ∑_{B₀ ⊔ ... ⊔ B_{m-1} = V, |B_j| = k} ∏_{j=0}^{m-2} det_{𝔽₂}(L[B_j, B_{j+1}]) = 1  (in 𝔽₂).
   In particular, there exists an ordered partition into `m` parts of size `k` whose
   consecutive `k × k` cross-adjacency matrices are all invertible over `𝔽₂`.
4. Paper 2, Lemma 3.2 (`pfaffian_halving_mod2`): Special case `r = 1` (`N = 2k`).
5. Paper 2, Theorem 6.1(b) (`all_k_disjoint_bases`):
   Every tournament on `N = 4(k + 2)` vertices (`k ≥ 1`) contains a `k`-subset `B₀` and
   two disjoint `k`-subsets `S₁, S₂ ⊆ V \ B₀` that are both bases of `[E_{B₀} | 1]` over `𝔽₂`.

Zero `sorry`, zero custom axioms.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

open scoped BigOperators
open Matrix

namespace Harborth.Paper2

/-- A tournament on vertex type `V`, encoded via its `𝔽₂`-valued adjacency matrix `adj`. -/
structure Tournament (V : Type*) where
  adj : V → V → ZMod 2
  irrefl : ∀ v, adj v v = 0
  complete : ∀ u v, u ≠ v → adj u v + adj v u = 1

/-! ### Part 1: Rédei's Theorem via Fixed-Point-Free Block-Swap Involution over `𝔽₂` -/

/-- Number of directed Hamiltonian paths modulo 2 for an arbitrary `ZMod 2`-valued digraph on `Fin m`. -/
def hamPathCount {m : ℕ} (A : Fin m → Fin m → ZMod 2) : ZMod 2 :=
  ∑ σ : Equiv.Perm (Fin m), ∏ j : Fin (m - 1), A (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩)

/-- Helper: in `ZMod 2`, `x + x = 0`. -/
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

/-- Helper: in `ZMod 2`, `x = y ↔ x + y = 0`. -/
private lemma zmod2_eq_iff_add_eq_zero (x y : ZMod 2) : x = y ↔ x + y = 0 := by
  revert x y; decide

/-- Sum over a finite type with a fixed-point-free weight-preserving involution vanishes in `ZMod 2`. -/
private lemma sum_eq_zero_of_fpf_involution {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ZMod 2) (ι : α → α)
    (hinv : ∀ x, ι (ι x) = x)
    (hfpf : ∀ x, ι x ≠ x)
    (hpres : ∀ x, f (ι x) = f x) :
    (∑ x : α, f x) = 0 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let S : Finset α := Finset.univ.filter (fun x => (e x).1 < (e (ι x)).1)
  have hdisj : Disjoint S (S.image ι) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hy
    rw [hinv] at hx1
    omega
  have hunion : S ∪ S.image ι = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hlt : (e x).1 < (e (ι x)).1
    · left
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · right
      refine ⟨ι x, ?_, hinv x⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hinv]
      have hne : (e x).1 ≠ (e (ι x)).1 := fun heq => hfpf x (e.injective (Fin.ext heq)).symm
      omega
  have hinj : Set.InjOn ι (S : Set α) := fun x _ y _ h => by
    have := congrArg ι h
    rwa [hinv, hinv] at this
  calc
    (∑ x : α, f x) = ∑ x ∈ S ∪ S.image ι, f x := by rw [hunion]
    _ = (∑ x ∈ S, f x) + ∑ x ∈ S.image ι, f x := Finset.sum_union hdisj
    _ = (∑ x ∈ S, f x) + ∑ x ∈ S, f (ι x) := by rw [Finset.sum_image hinj]
    _ = (∑ x ∈ S, f x) + ∑ x ∈ S, f x := by simp only [hpres]
    _ = 0 := zmod2_add_self _

/-- Core Rédei complement-duality identity: if `G₂ u v = 1 + G₀ v u` for all `u ≠ v`,
then `hamPathCount G₂ = hamPathCount G₀` in `ZMod 2`. -/
private lemma hamPathCount_complement_eq {m : ℕ} (G₀ G₂ : Fin m → Fin m → ZMod 2)
    (hcomp : ∀ u v : Fin m, u ≠ v → G₂ u v = 1 + G₀ v u) :
    hamPathCount G₂ = hamPathCount G₀ := by
  classical
  cases m with
  | zero => simp [hamPathCount]
  | succ m' =>
    cases m' with
    | zero => simp [hamPathCount]
    | succ m'' =>
      let n := m'' + 1
      have hexp : hamPathCount G₂ =
          ∑ I : Finset (Fin n), ∑ σ : Equiv.Perm (Fin (n + 1)),
            ∏ j ∈ I, G₀ (σ ⟨j.1 + 1, by omega⟩) (σ ⟨j.1, by omega⟩) := by
        unfold hamPathCount
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        calc
          (∏ j : Fin (m'' + 1 + 1 - 1), G₂ (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩))
              = ∏ j : Fin n, (G₀ (σ ⟨j.1 + 1, by omega⟩) (σ ⟨j.1, by omega⟩) + 1) := by
                refine Finset.prod_congr rfl fun j _ => ?_
                have hne : σ ⟨j.1, by omega⟩ ≠ σ ⟨j.1 + 1, by omega⟩ := fun h => by
                  have := σ.injective h
                  simp [Fin.ext_iff] at this
                rw [hcomp _ _ hne, add_comm]
          _ = ∑ I : Finset (Fin n), ∏ j ∈ I, G₀ (σ ⟨j.1 + 1, by omega⟩) (σ ⟨j.1, by omega⟩) := by
                rw [Finset.prod_add_one]
                rfl
      rw [hexp]
      let NonUniv := {I : Finset (Fin n) // I ≠ Finset.univ}
      have hsplit :
          (∑ I : Finset (Fin n), ∑ σ : Equiv.Perm (Fin (n + 1)),
            ∏ j ∈ I, G₀ (σ ⟨j.1 + 1, by omega⟩) (σ ⟨j.1, by omega⟩)) =
          (∑ σ : Equiv.Perm (Fin (n + 1)),
            ∏ j : Fin n, G₀ (σ ⟨j.1 + 1, by omega⟩) (σ ⟨j.1, by omega⟩)) +
          ∑ p : NonUniv × Equiv.Perm (Fin (n + 1)),
            ∏ j ∈ p.1.1, G₀ (p.2 ⟨j.1 + 1, by omega⟩) (p.2 ⟨j.1, by omega⟩) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin n)))]
        congr 1
        rw [Fintype.sum_prod_type]
        exact Finset.sum_subtype (Finset.univ.erase Finset.univ)
          (p := fun I : Finset (Fin n) => I ≠ Finset.univ)
          (by intro x; simp)
          (fun I => ∑ σ : Equiv.Perm (Fin (n + 1)),
            ∏ j ∈ I, G₀ (σ ⟨j.1 + 1, by omega⟩) (σ ⟨j.1, by omega⟩))
      rw [hsplit]
      have hfirst :
          (∑ σ : Equiv.Perm (Fin (n + 1)),
            ∏ j : Fin n, G₀ (σ ⟨j.1 + 1, by omega⟩) (σ ⟨j.1, by omega⟩)) = hamPathCount G₀ := by
        unfold hamPathCount
        let revPerm : Equiv.Perm (Fin (n + 1)) :=
          { toFun := Fin.rev
            invFun := Fin.rev
            left_inv := Fin.rev_rev
            right_inv := Fin.rev_rev }
        refine Fintype.sum_equiv (Equiv.mulRight revPerm) _ _ fun σ => ?_
        let revEdge : Fin n ≃ Fin n :=
          { toFun := Fin.rev
            invFun := Fin.rev
            left_inv := Fin.rev_rev
            right_inv := Fin.rev_rev }
        refine Fintype.prod_equiv revEdge _ _ fun j => ?_
        change G₀ (σ ⟨j.1 + 1, by omega⟩) (σ ⟨j.1, by omega⟩) =
          G₀ (σ (Fin.rev ⟨(Fin.rev j).1, by omega⟩)) (σ (Fin.rev ⟨(Fin.rev j).1 + 1, by omega⟩))
        have h1 : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) = Fin.rev ⟨(Fin.rev j).1, by omega⟩ := by
          ext; simp [Fin.rev]; omega
        have h2 : (⟨j.1, by omega⟩ : Fin (n + 1)) = Fin.rev ⟨(Fin.rev j).1 + 1, by omega⟩ := by
          ext; simp [Fin.rev]; omega
        rw [← h1, ← h2]
      have hsecond :
          (∑ p : NonUniv × Equiv.Perm (Fin (n + 1)),
            ∏ j ∈ p.1.1, G₀ (p.2 ⟨j.1 + 1, by omega⟩) (p.2 ⟨j.1, by omega⟩)) = 0 := by
        have hnonempty : ∀ I : NonUniv, (Finset.univ \ I.1).Nonempty := fun I => by
          rw [Finset.sdiff_nonempty]
          intro hsub
          exact I.2 (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
        let k1 : NonUniv → ℕ := fun I => ((Finset.univ \ I.1).min' (hnonempty I)).1
        have hk1_lt : ∀ I : NonUniv, k1 I < n := fun I =>
          ((Finset.univ \ I.1).min' (hnonempty I)).2
        have hk1_not_mem : ∀ I : NonUniv, (⟨k1 I, hk1_lt I⟩ : Fin n) ∉ I.1 := by
          intro I
          have hmem := Finset.min'_mem (Finset.univ \ I.1) (hnonempty I)
          exact (Finset.mem_sdiff.mp hmem).2
        have hk1_min : ∀ (I : NonUniv) (j : Fin n), j.1 < k1 I → j ∈ I.1 := by
          intro I j hj
          by_contra hnot
          have hmem : j ∈ Finset.univ \ I.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩
          have hle := Finset.min'_le (Finset.univ \ I.1) j hmem
          have : k1 I ≤ j.1 := hle
          omega
        let k2 : NonUniv → ℕ := fun I =>
          let S := (Finset.univ \ I.1).filter (fun j : Fin n => k1 I < j.1)
          if hS : S.Nonempty then (S.min' hS).1 else n
        have hk2_gt : ∀ I : NonUniv, k1 I < k2 I := by
          intro I
          dsimp only [k2]
          split_ifs with hS
          · exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
          · exact hk1_lt I
        have hk2_le : ∀ I : NonUniv, k2 I ≤ n := by
          intro I
          dsimp only [k2]
          split_ifs with hS
          · exact Nat.le_of_lt (Finset.min' _ hS).2
          · exact le_rfl
        have hk2_not_mem : ∀ (I : NonUniv) (hlt : k2 I < n), (⟨k2 I, hlt⟩ : Fin n) ∉ I.1 := by
          intro I hlt
          dsimp only [k2] at hlt ⊢
          split_ifs at hlt ⊢ with hS
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1).2
          · exact absurd hlt (lt_irrefl n)
        have hk2_min : ∀ (I : NonUniv) (j : Fin n), k1 I < j.1 → j.1 < k2 I → j ∈ I.1 := by
          intro I j hgt hlt
          by_contra hnot
          have hmem : j ∈ (Finset.univ \ I.1).filter (fun x : Fin n => k1 I < x.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩, hgt⟩
          have hS : ((Finset.univ \ I.1).filter (fun x : Fin n => k1 I < x.1)).Nonempty := ⟨j, hmem⟩
          have hle := Finset.min'_le _ j hmem
          dsimp only [k2] at hlt
          rw [dif_pos hS] at hlt
          have : (Finset.min' _ hS).1 ≤ j.1 := hle
          omega
        let blockSwap (a b : ℕ) (hab : a + b ≤ n + 1) : Equiv.Perm (Fin (n + 1)) :=
          { toFun := fun i =>
              if h1 : i.1 < b then ⟨i.1 + a, by omega⟩
              else if h2 : i.1 < a + b then ⟨i.1 - b, by omega⟩
              else i
            invFun := fun i =>
              if h1 : i.1 < a then ⟨i.1 + b, by omega⟩
              else if h2 : i.1 < a + b then ⟨i.1 - a, by omega⟩
              else i
            left_inv := fun i => by
              ext; dsimp only
              by_cases h1 : i.1 < b
              · simp only [h1, ↓reduceDIte]
                have h2 : ¬ (i.1 + a < a) := by omega
                have h3 : i.1 + a < a + b := by omega
                simp only [h2, h3, ↓reduceDIte]; omega
              · by_cases h2 : i.1 < a + b
                · simp only [h1, h2, ↓reduceDIte]
                  have h3 : i.1 - b < a := by omega
                  simp only [h3, ↓reduceDIte]; omega
                · simp only [h1, h2, ↓reduceDIte]
                  have h3 : ¬ (i.1 < a) := by omega
                  simp only [h3, ↓reduceDIte]
            right_inv := fun i => by
              ext; dsimp only
              by_cases h1 : i.1 < a
              · simp only [h1, ↓reduceDIte]
                have h2 : ¬ (i.1 + b < b) := by omega
                have h3 : i.1 + b < a + b := by omega
                simp only [h2, h3, ↓reduceDIte]; omega
              · by_cases h2 : i.1 < a + b
                · simp only [h1, h2, ↓reduceDIte]
                  have h3 : i.1 - a < b := by omega
                  simp only [h3, ↓reduceDIte]; omega
                · simp only [h1, h2, ↓reduceDIte]
                  have h3 : ¬ (i.1 < b) := by omega
                  simp only [h3, ↓reduceDIte] }
        let swapI (I : NonUniv) : NonUniv :=
          let k1' := k2 I - k1 I - 1
          let I' : Finset (Fin n) :=
            Finset.univ.filter (fun j : Fin n =>
              if j.1 < k2 I then j.1 ≠ k1' else j ∈ I.1)
          ⟨I', by
            intro huniv
            have hmem : (⟨k1', by have := hk2_gt I; have := hk2_le I; omega⟩ : Fin n) ∈ I' := by
              rw [huniv]; exact Finset.mem_univ _
            simp only [I', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            have hlt : k1' < k2 I := by have := hk2_gt I; omega
            simp [hlt] at hmem⟩
        have hk1_swap : ∀ I : NonUniv, k1 (swapI I) = k2 I - k1 I - 1 := by
          intro I
          have hgt := hk2_gt I
          have hle := hk2_le I
          let k1' := k2 I - k1 I - 1
          have hk1'_lt : k1' < n := by omega
          have hnot : (⟨k1', hk1'_lt⟩ : Fin n) ∉ (swapI I).1 := by
            dsimp only [swapI]
            rw [Finset.mem_filter]
            rintro ⟨_, hcond⟩
            have hlt : k1' < k2 I := by omega
            simp only [hlt, ↓reduceIte] at hcond
            exact hcond rfl
          have hle1 : k1 (swapI I) ≤ k1' := by
            have hmem : (⟨k1', hk1'_lt⟩ : Fin n) ∈ Finset.univ \ (swapI I).1 :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            exact Finset.min'_le _ _ hmem
          have hge1 : k1' ≤ k1 (swapI I) := by
            by_contra hlt
            push Not at hlt
            have hmem : (⟨k1 (swapI I), hk1_lt (swapI I)⟩ : Fin n) ∈ (swapI I).1 := by
              dsimp only [swapI]
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              dsimp only [Fin.val_mk]
              have hlt2 : k1 (swapI I) < k2 I := by omega
              have hne2 : k1 (swapI I) ≠ k2 I - k1 I - 1 := by omega
              rw [if_pos hlt2]; exact hne2
            exact hk1_not_mem (swapI I) hmem
          omega
        have hk2_swap : ∀ I : NonUniv, k2 (swapI I) = k2 I := by
          intro I
          have hgt := hk2_gt I
          have hle := hk2_le I
          have hk1s := hk1_swap I
          by_cases hkn : k2 I < n
          · have hnot : (⟨k2 I, hkn⟩ : Fin n) ∉ (swapI I).1 := by
              dsimp only [swapI]
              rw [Finset.mem_filter]
              rintro ⟨_, hcond⟩
              simp only [lt_irrefl, ↓reduceIte] at hcond
              exact hk2_not_mem I hkn hcond
            have hmem : (⟨k2 I, hkn⟩ : Fin n) ∈
                (Finset.univ \ (swapI I).1).filter (fun j : Fin n => k1 (swapI I) < j.1) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, ?_⟩
              dsimp only
              omega
            have hS : ((Finset.univ \ (swapI I).1).filter (fun j : Fin n => k1 (swapI I) < j.1)).Nonempty :=
              ⟨_, hmem⟩
            have hle2 : k2 (swapI I) ≤ k2 I := by
              dsimp only [k2]; rw [dif_pos hS]
              exact Finset.min'_le _ _ hmem
            have hge2 : k2 I ≤ k2 (swapI I) := by
              by_contra hlt
              push Not at hlt
              have hlt_n : k2 (swapI I) < n := by omega
              have hmem2 : (⟨k2 (swapI I), hlt_n⟩ : Fin n) ∈ (swapI I).1 := by
                dsimp only [swapI]
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                dsimp only [Fin.val_mk]
                have hne : k2 (swapI I) ≠ k2 I - k1 I - 1 := by
                  have := hk2_gt (swapI I); omega
                rw [if_pos hlt]; exact hne
              exact hk2_not_mem (swapI I) hlt_n hmem2
            omega
          · have hkeq : k2 I = n := by omega
            have hempty : ¬ ((Finset.univ \ (swapI I).1).filter
                (fun j : Fin n => k1 (swapI I) < j.1)).Nonempty := by
              rintro ⟨j, hj⟩
              simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
              have hmem : j ∈ (swapI I).1 := by
                dsimp only [swapI]
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have hjlt : j.1 < k2 I := by omega
                have hjne : j.1 ≠ k2 I - k1 I - 1 := by omega
                simp [hjlt, hjne]
              exact hj.1 hmem
            have hk2_eq : k2 (swapI I) = n := by
              dsimp only [k2]; rw [dif_neg hempty]
            omega
        have hswapI_inv : ∀ I : NonUniv, swapI (swapI I) = I := by
          intro I
          apply Subtype.ext
          ext j
          have hgt := hk2_gt I
          have hk1s := hk1_swap I
          have hk2s := hk2_swap I
          simp only [swapI, Finset.mem_filter, Finset.mem_univ, true_and, hk2s]
          by_cases hj : j.1 < k2 I
          · simp only [hj, ↓reduceIte]
            have hcalc : k2 I - (k2 I - k1 I - 1) - 1 = k1 I := by omega
            rw [hk1s, hcalc]
            constructor
            · intro hne
              by_cases hlt : j.1 < k1 I
              · exact hk1_min I j hlt
              · exact hk2_min I j (by omega) hj
            · intro hmem heq
              have hjeq : (⟨k1 I, hk1_lt I⟩ : Fin n) = j := Fin.ext heq.symm
              exact hk1_not_mem I (hjeq ▸ hmem)
          · simp only [hj, ↓reduceIte]
        let ι : NonUniv × Equiv.Perm (Fin (n + 1)) → NonUniv × Equiv.Perm (Fin (n + 1)) :=
          fun p => (swapI p.1, p.2 * blockSwap (k1 p.1 + 1) (k2 p.1 - k1 p.1)
            (by have := hk2_gt p.1; have := hk2_le p.1; omega))
        refine sum_eq_zero_of_fpf_involution _ ι ?_ ?_ ?_
        · rintro ⟨I, σ⟩
          apply Prod.ext
          · exact hswapI_inv I
          · dsimp only [ι]
            apply Equiv.Perm.ext
            intro i
            have hgt := hk2_gt I
            have hle := hk2_le I
            have hk1s := hk1_swap I
            have hk2s := hk2_swap I
            simp only [Equiv.Perm.mul_apply, blockSwap, Equiv.coe_fn_mk]
            congr 1
            apply Fin.ext
            by_cases h1 : i.1 < k2 (swapI I) - k1 (swapI I)
            · simp only [h1, ↓reduceDIte]
              have h2 : ¬ (i.1 + (k1 (swapI I) + 1) < k2 I - k1 I) := by omega
              have h3 : i.1 + (k1 (swapI I) + 1) < k1 I + 1 + (k2 I - k1 I) := by omega
              simp only [h2, h3, ↓reduceDIte]; omega
            · by_cases h2 : i.1 < k1 (swapI I) + 1 + (k2 (swapI I) - k1 (swapI I))
              · simp only [h1, h2, ↓reduceDIte]
                have h3 : i.1 - (k2 (swapI I) - k1 (swapI I)) < k2 I - k1 I := by omega
                simp only [h3, ↓reduceDIte]; omega
              · simp only [h1, h2, ↓reduceDIte]
                have h3 : ¬ (i.1 < k2 I - k1 I) := by omega
                have h4 : ¬ (i.1 < k1 I + 1 + (k2 I - k1 I)) := by omega
                simp only [h3, h4, ↓reduceDIte]
        · rintro ⟨I, σ⟩ heq
          have h2 : (ι (I, σ)).2 0 = σ 0 := congrArg (fun q => q.2 0) heq
          dsimp only [ι, Equiv.Perm.mul_apply, blockSwap, Equiv.coe_fn_mk] at h2
          have hgt := hk2_gt I
          have h0 : (0 : Fin (n + 1)).1 < k2 I - k1 I := by
            simp only [Fin.val_zero]; omega
          simp only [h0, ↓reduceDIte] at h2
          have hinj := σ.injective h2
          simp [Fin.ext_iff] at hinj
        · rintro ⟨I, σ⟩
          dsimp only [ι]
          have hgt := hk2_gt I
          have hle := hk2_le I
          let a := k1 I + 1
          let b := k2 I - k1 I
          have ha_def : a = k1 I + 1 := rfl
          have hb_def : b = k2 I - k1 I := rfl
          let edgeMap (j : Fin n) : Fin n :=
            if hj1 : j.1 < b - 1 then ⟨j.1 + a, by omega⟩
            else if hj2 : j.1 = b - 1 then ⟨k1 I, hk1_lt I⟩
            else if hj3 : j.1 < k2 I then ⟨j.1 - b, by omega⟩
            else j
          refine Finset.prod_bij (fun j _ => edgeMap j) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [swapI, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            dsimp only [edgeMap]
            split_ifs with h1 h2 h3
            · exact hk2_min I _ (by dsimp only; omega) (by dsimp only; omega)
            · exfalso
              have hlt : j.1 < k2 I := by omega
              simp only [hlt, ↓reduceIte] at hj
              exact hj (by omega)
            · exact hk1_min I _ (by dsimp only; omega)
            · simp only [show ¬ j.1 < k2 I by omega, ↓reduceIte] at hj; exact hj
          · intro j1 hj1 j2 hj2 heq
            simp only [swapI, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            dsimp only [edgeMap] at heq
            ext
            split_ifs at heq <;> (have hval := congrArg Fin.val heq; (try dsimp only at hval); omega)
          · intro j hj
            by_cases hlt1 : j.1 < k1 I
            · refine ⟨⟨j.1 + b, by omega⟩, ?_, ?_⟩
              · simp only [swapI, Finset.mem_filter, Finset.mem_univ, true_and]
                have hlt' : j.1 + b < k2 I := by omega
                have hne' : j.1 + b ≠ k2 I - k1 I - 1 := by omega
                simp [hlt', hne']
              · ext; dsimp only [edgeMap]
                split_ifs <;> (try dsimp only) <;> omega
            · by_cases hlt2 : j.1 < k2 I
              · have hne : j.1 ≠ k1 I := fun heq => by
                  have hjeq : (⟨k1 I, hk1_lt I⟩ : Fin n) = j := Fin.ext heq.symm
                  exact hk1_not_mem I (hjeq ▸ hj)
                refine ⟨⟨j.1 - a, by omega⟩, ?_, ?_⟩
                · simp only [swapI, Finset.mem_filter, Finset.mem_univ, true_and]
                  have hlt' : j.1 - a < k2 I := by omega
                  have hne' : j.1 - a ≠ k2 I - k1 I - 1 := by omega
                  simp [hlt', hne']
                · ext; dsimp only [edgeMap]
                  split_ifs <;> (try dsimp only) <;> omega
              · refine ⟨j, ?_, ?_⟩
                · simp only [swapI, Finset.mem_filter, Finset.mem_univ, true_and, hlt2, ↓reduceIte]
                  exact hj
                · ext; dsimp only [edgeMap]
                  split_ifs <;> (try dsimp only) <;> omega
          · intro j hj
            simp only [swapI, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [Equiv.Perm.mul_apply, blockSwap, Equiv.coe_fn_mk]
            dsimp only [edgeMap]
            by_cases h1 : j.1 < b - 1
            · have h1a : j.1 + 1 < k2 I - k1 I := by omega
              have h1b : j.1 < k2 I - k1 I := by omega
              simp only [h1, h1a, h1b, ↓reduceDIte]
              congr 2; ext; dsimp only; omega
            · by_cases h2 : j.1 = b - 1
              · exfalso
                have hlt : j.1 < k2 I := by omega
                simp only [hlt, ↓reduceIte] at hj
                exact hj (by omega)
              · by_cases h3 : j.1 < k2 I
                · have h3a : ¬ (j.1 + 1 < k2 I - k1 I) := by omega
                  have h3b : j.1 + 1 < k1 I + 1 + (k2 I - k1 I) := by omega
                  have h3c : ¬ (j.1 < k2 I - k1 I) := by omega
                  have h3d : j.1 < k1 I + 1 + (k2 I - k1 I) := by omega
                  simp only [h1, h2, h3, h3a, h3b, h3c, h3d, ↓reduceDIte]
                  congr 2; ext; dsimp only; omega
                · have hne_k2 : j.1 ≠ k2 I := by
                    intro heq_k2
                    simp only [h3, ↓reduceIte] at hj
                    have hlt_n : k2 I < n := heq_k2 ▸ j.2
                    have hjeq : (⟨k2 I, hlt_n⟩ : Fin n) = j := Fin.ext heq_k2.symm
                    exact hk2_not_mem I hlt_n (hjeq ▸ hj)
                  have h4a : ¬ (j.1 + 1 < k2 I - k1 I) := by omega
                  have h4b : ¬ (j.1 + 1 < k1 I + 1 + (k2 I - k1 I)) := by omega
                  have h4c : ¬ (j.1 < k2 I - k1 I) := by omega
                  have h4d : ¬ (j.1 < k1 I + 1 + (k2 I - k1 I)) := by omega
                  simp only [h1, h2, h3, h4a, h4b, h4c, h4d, ↓reduceDIte]
      rw [hfirst, hsecond, add_zero]

/-- Single-arc flip invariance of `hamPathCount` over `ZMod 2`. -/
private lemma hamPathCount_flip_arc {m : ℕ} (T T' : Tournament (Fin m)) (a b : Fin m) (hab : a ≠ b)
    (hother : ∀ u v : Fin m, (u ≠ a ∨ v ≠ b) → (u ≠ b ∨ v ≠ a) → T'.adj u v = T.adj u v)
    (hflip : T'.adj a b = T.adj a b + 1) :
    hamPathCount T'.adj = hamPathCount T.adj := by
  -- Define `G₀` (both `(a,b)` and `(b,a)` set to `0`) and `G₂` (both set to `1`)
  let G₀ : Fin m → Fin m → ZMod 2 := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 0 else T.adj u v
  let G₂ : Fin m → Fin m → ZMod 2 := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else T.adj u v
  have hcomp : ∀ u v : Fin m, u ≠ v → G₂ u v = 1 + G₀ v u := by
    intro u v huv
    dsimp only [G₀, G₂]
    by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · have h' : (v = a ∧ u = b) ∨ (v = b ∧ u = a) := by tauto
      simp [h, h']
    · have h' : ¬ ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by tauto
      simp only [h, h', ↓reduceIte]
      have hc := T.complete u v huv
      rw [zmod2_eq_iff_add_eq_zero]
      calc T.adj u v + (1 + T.adj v u) = (T.adj u v + T.adj v u) + 1 := by ring
        _ = 1 + 1 := by rw [hc]
        _ = 0 := zmod2_add_self 1
  have hG : hamPathCount G₂ = hamPathCount G₀ := hamPathCount_complement_eq G₀ G₂ hcomp
  have hflip_ba : T'.adj b a = T.adj b a + 1 := by
    have c1 := T.complete a b hab
    have c2 := T'.complete a b hab
    rw [zmod2_eq_iff_add_eq_zero]
    calc T'.adj b a + (T.adj b a + 1)
        = (T'.adj a b + T'.adj b a) + (T.adj a b + T.adj b a) + (T'.adj a b + T.adj a b + 1) := by
          have : (2 : ZMod 2) = 0 := rfl
          linear_combination -T'.adj a b * this - T.adj a b * this
      _ = 1 + 1 + ((T.adj a b + 1) + T.adj a b + 1) := by rw [c1, c2, hflip]
      _ = 0 := by
          have : (2 : ZMod 2) = 0 := rfl
          linear_combination T.adj a b * this + 2 * this
  -- Pointwise for every `σ`, `∏ T' + ∏ T = ∏ G₂ + ∏ G₀`
  have hsum : hamPathCount T'.adj + hamPathCount T.adj = hamPathCount G₂ + hamPathCount G₀ := by
    unfold hamPathCount
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hex : ∃ j : Fin (m - 1),
        (σ ⟨j.1, by omega⟩ = a ∧ σ ⟨j.1 + 1, by omega⟩ = b) ∨
        (σ ⟨j.1, by omega⟩ = b ∧ σ ⟨j.1 + 1, by omega⟩ = a)
    · rcases hex with ⟨j₀, hj₀⟩
      have hother_j : ∀ j : Fin (m - 1), j ≠ j₀ →
          ¬ ((σ ⟨j.1, by omega⟩ = a ∧ σ ⟨j.1 + 1, by omega⟩ = b) ∨
             (σ ⟨j.1, by omega⟩ = b ∧ σ ⟨j.1 + 1, by omega⟩ = a)) := by
        intro j hne h
        rcases hj₀ with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩ <;> rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · have := σ.injective (ha.trans ha0.symm)
          exact hne (Fin.ext (by simpa [Fin.ext_iff] using this))
        · have h1 := σ.injective (ha.trans ha0.symm)
          have h2 := σ.injective (hb.trans hb0.symm)
          simp [Fin.ext_iff] at h1 h2; omega
        · have h1 := σ.injective (ha.trans ha0.symm)
          have h2 := σ.injective (hb.trans hb0.symm)
          simp [Fin.ext_iff] at h1 h2; omega
        · have := σ.injective (hb.trans hb0.symm)
          exact hne (Fin.ext (by simpa [Fin.ext_iff] using this))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hrest_T' : (∏ x ∈ Finset.univ.erase j₀, T'.adj (σ ⟨x.1, by omega⟩) (σ ⟨x.1 + 1, by omega⟩)) =
          ∏ x ∈ Finset.univ.erase j₀, T.adj (σ ⟨x.1, by omega⟩) (σ ⟨x.1 + 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hn := hother_j j (Finset.ne_of_mem_erase hj)
        exact hother _ _ (by tauto) (by tauto)
      have hrest_G2 : (∏ x ∈ Finset.univ.erase j₀, G₂ (σ ⟨x.1, by omega⟩) (σ ⟨x.1 + 1, by omega⟩)) =
          ∏ x ∈ Finset.univ.erase j₀, T.adj (σ ⟨x.1, by omega⟩) (σ ⟨x.1 + 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hn := hother_j j (Finset.ne_of_mem_erase hj)
        simp [G₂, hn]
      have hrest_G0 : (∏ x ∈ Finset.univ.erase j₀, G₀ (σ ⟨x.1, by omega⟩) (σ ⟨x.1 + 1, by omega⟩)) =
          ∏ x ∈ Finset.univ.erase j₀, T.adj (σ ⟨x.1, by omega⟩) (σ ⟨x.1 + 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hn := hother_j j (Finset.ne_of_mem_erase hj)
        simp [G₀, hn]
      rw [hrest_T', hrest_G2, hrest_G0, ← add_mul, ← add_mul]
      congr 1
      have hG2_j0 : G₂ (σ ⟨j₀.1, by omega⟩) (σ ⟨j₀.1 + 1, by omega⟩) = 1 := by simp [G₂, hj₀]
      have hG0_j0 : G₀ (σ ⟨j₀.1, by omega⟩) (σ ⟨j₀.1 + 1, by omega⟩) = 0 := by simp [G₀, hj₀]
      rw [hG2_j0, hG0_j0, add_zero]
      rcases hj₀ with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [ha, hb, hflip]
        have h2 : (2 : ZMod 2) = 0 := rfl
        linear_combination T.adj a b * h2
      · rw [hb, ha, hflip_ba]
        have h2 : (2 : ZMod 2) = 0 := rfl
        linear_combination T.adj b a * h2
    · push Not at hex
      have h1 : (∏ j : Fin (m - 1), T'.adj (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩)) =
          ∏ j : Fin (m - 1), T.adj (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩) :=
        Finset.prod_congr rfl fun j _ => hother _ _ (by have := hex j; tauto) (by have := hex j; tauto)
      have h2 : (∏ j : Fin (m - 1), G₂ (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩)) =
          ∏ j : Fin (m - 1), T.adj (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩) :=
        Finset.prod_congr rfl fun j _ => by
          have hne := hex j
          have hnot : ¬ ((σ ⟨j.1, by omega⟩ = a ∧ σ ⟨j.1 + 1, by omega⟩ = b) ∨
                         (σ ⟨j.1, by omega⟩ = b ∧ σ ⟨j.1 + 1, by omega⟩ = a)) := by tauto
          simp [G₂, hnot]
      have h3 : (∏ j : Fin (m - 1), G₀ (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩)) =
          ∏ j : Fin (m - 1), T.adj (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩) :=
        Finset.prod_congr rfl fun j _ => by
          have hne := hex j
          have hnot : ¬ ((σ ⟨j.1, by omega⟩ = a ∧ σ ⟨j.1 + 1, by omega⟩ = b) ∨
                         (σ ⟨j.1, by omega⟩ = b ∧ σ ⟨j.1 + 1, by omega⟩ = a)) := by tauto
          simp [G₀, hnot]
      rw [h1, h2, h3]
  rw [hG, zmod2_add_self] at hsum
  exact (zmod2_eq_iff_add_eq_zero _ _).mpr hsum

/-- The standard transitive tournament on `Fin m` (`u → v` iff `u < v`). -/
private def transTournament (m : ℕ) : Tournament (Fin m) where
  adj u v := if u.1 < v.1 then 1 else 0
  irrefl v := by simp
  complete u v huv := by
    have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    by_cases h : u.1 < v.1
    · have h2 : ¬ v.1 < u.1 := by omega
      simp [h, h2]
    · have h2 : v.1 < u.1 := by omega
      simp [h, h2]

/-- The transitive tournament on `Fin m` has exactly `1` directed Hamiltonian path. -/
private lemma hamPathCount_trans (m : ℕ) : hamPathCount (transTournament m).adj = 1 := by
  cases m with
  | zero => simp [hamPathCount]
  | succ m =>
    unfold hamPathCount
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
    · refine Finset.prod_eq_one fun j _ => ?_
      simp [transTournament]
    · intro σ _ hσ
      have hnot_inc : ∃ j : Fin m, ¬ (σ ⟨j.1, by omega⟩).1 < (σ ⟨j.1 + 1, by omega⟩).1 := by
        by_contra hall
        push Not at hall
        have hmono : StrictMono σ := by
          intro a b hab
          have hstep : ∀ d : ℕ, ∀ (ha : a.1 + d < m + 1), (σ a).1 + d ≤ (σ ⟨a.1 + d, ha⟩).1 := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro ha
              have hprev := ih (by omega)
              have hj := hall ⟨a.1 + d, by omega⟩
              dsimp only at hj
              have heq1 : (⟨(⟨a.1 + d, by omega⟩ : Fin m).1, by omega⟩ : Fin (m + 1)) = ⟨a.1 + d, by omega⟩ := rfl
              have heq2 : (⟨(⟨a.1 + d, by omega⟩ : Fin m).1 + 1, by omega⟩ : Fin (m + 1)) = ⟨a.1 + (d + 1), ha⟩ := by
                ext; simp; omega
              rw [heq1, heq2] at hj
              omega
          have hlt_ab : a.1 < b.1 := hab
          have := hstep (b.1 - a.1) (by omega)
          have hba : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (m + 1)) = b := Fin.ext (by dsimp only; omega)
          rw [hba] at this
          show (σ a).1 < (σ b).1
          omega
        have hid : σ = 1 := by
          ext i
          have hge : ∀ x : Fin (m + 1), x.1 ≤ (σ x).1 := by
            intro x
            induction x using Fin.induction with
            | zero => exact Nat.zero_le _
            | succ x ih =>
              have hlt : (σ x.castSucc).1 < (σ x.succ).1 := hmono (Fin.castSucc_lt_succ)
              simp only [Fin.val_castSucc, Fin.val_succ] at ih hlt ⊢
              omega
          have hsum : ∑ x : Fin (m + 1), (σ x).1 = ∑ x : Fin (m + 1), x.1 :=
            Fintype.sum_equiv σ (fun x => (σ x).1) (fun x => x.1) (fun _ => rfl)
          have hall_eq : ∀ x ∈ (Finset.univ : Finset (Fin (m + 1))), x.1 = (σ x).1 := by
            have hsub : ∑ x : Fin (m + 1), ((σ x).1 - x.1) = 0 := by
              have := Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin (m + 1))))
                (f := fun x => (σ x).1) (g := fun x => x.1) (fun x _ => hge x)
              omega
            intro x hx
            have h0 := Finset.sum_eq_zero_iff.mp hsub x hx
            have := hge x
            omega
          exact (hall_eq i (Finset.mem_univ i)).symm
        exact hσ hid
      rcases hnot_inc with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      dsimp only [transTournament]
      rw [if_neg hj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Rédei's Theorem (over `ZMod 2`):**
Every tournament on `Fin m` has an odd number of directed Hamiltonian paths. -/
theorem redei_odd_hamPaths {m : ℕ} (T : Tournament (Fin m)) :
    hamPathCount T.adj = 1 := by
  let badPairs (T : Tournament (Fin m)) : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p => p.1.1 < p.2.1 ∧ T.adj p.1 p.2 = 0)
  suffices h : ∀ k : ℕ, ∀ T : Tournament (Fin m), (badPairs T).card = k → hamPathCount T.adj = 1 by
    exact h (badPairs T).card T rfl
  intro k
  induction k with
  | zero =>
    intro T h0
    have heq : T.adj = (transTournament m).adj := by
      funext u v
      by_cases huv : u = v
      · subst huv; simp [T.irrefl, transTournament]
      · by_cases hlt : u.1 < v.1
        · have hnot : (u, v) ∉ badPairs T := by
            rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty _
          simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, hlt, true_and] at hnot
          have h1 : T.adj u v = 1 := by
            generalize T.adj u v = z at hnot ⊢
            revert z hnot; decide
          dsimp only [transTournament]; rw [if_pos hlt, h1]
        · have hgt : v.1 < u.1 := by
            have : u.1 ≠ v.1 := fun h => huv (Fin.ext h); omega
          have hnot : (v, u) ∉ badPairs T := by
            rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty _
          simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, hgt, true_and] at hnot
          have h1 : T.adj v u = 1 := by
            generalize T.adj v u = z at hnot ⊢
            revert z hnot; decide
          have hc := T.complete u v huv
          rw [h1] at hc
          have h0' : T.adj u v = 0 := by
            generalize T.adj u v = z at hc ⊢
            revert z hc; decide
          dsimp only [transTournament]; rw [if_neg hlt, h0']
    rw [heq, hamPathCount_trans]
  | succ k ih =>
    intro T hcard
    have hne : (badPairs T).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨⟨a, b⟩, hab_mem⟩
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab_mem
    have hab : a ≠ b := fun h => by rw [h] at hab_mem; exact lt_irrefl _ hab_mem.1
    let T' : Tournament (Fin m) :=
      { adj := fun u v =>
          if u = a ∧ v = b then 1
          else if u = b ∧ v = a then 0
          else T.adj u v
        irrefl := fun v => by
          split_ifs with h1 h2
          · exact absurd (h1.1.symm.trans h1.2) hab
          · rfl
          · exact T.irrefl v
        complete := fun u v huv => by
          by_cases h1 : u = a ∧ v = b
          · rcases h1 with ⟨rfl, rfl⟩
            simp [hab, hab.symm]
          · by_cases h2 : u = b ∧ v = a
            · rcases h2 with ⟨rfl, rfl⟩
              simp [hab, hab.symm]
            · have h3 : ¬ (v = a ∧ u = b) := fun ⟨hva, hub⟩ => h2 ⟨hub, hva⟩
              have h4 : ¬ (v = b ∧ u = a) := fun ⟨hvb, hua⟩ => h1 ⟨hua, hvb⟩
              simp only [h1, h2, h3, h4, ↓reduceIte]
              exact T.complete u v huv }
    have hflip : T'.adj a b = T.adj a b + 1 := by
      simp [T', hab_mem.2]
    have hother : ∀ u v : Fin m, (u ≠ a ∨ v ≠ b) → (u ≠ b ∨ v ≠ a) → T'.adj u v = T.adj u v := by
      intro u v h1 h2
      have h1' : ¬ (u = a ∧ v = b) := by tauto
      have h2' : ¬ (u = b ∧ v = a) := by tauto
      simp [T', h1', h2']
    have hbad' : badPairs T' = (badPairs T).erase (a, b) := by
      ext ⟨u, v⟩
      simp only [badPairs, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [T']
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          have hlt : ¬ u.1 < v.1 := by have := hab_mem.1; omega
          simp [hlt]
        · have hne : (u, v) ≠ (a, b) := fun h => h1 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          simp [T', h1, h2, hne]
    have hcard' : (badPairs T').card = k := by
      rw [hbad', Finset.card_erase_of_mem]
      · omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_mem⟩
    rw [← hamPathCount_flip_arc T T' a b hab hother hflip]
    exact ih T' hcard'

/-! ### Part 2: Odd Partition Count for `2^r * k` into `k` Blocks of Size `2^r` -/

/-- Binary Lucas parity: `choose (2^r * k + (2^r - 1)) (2^r - 1)` is always odd! -/
theorem odd_choose_pow_two_sub_one (r k : ℕ) :
    Odd (Nat.choose (2 ^ r * k + (2 ^ r - 1)) (2 ^ r - 1)) := by
  rw [Nat.odd_iff]
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have h1 : 2 ^ (r + 1) * k + (2 ^ (r + 1) - 1) = 2 * (2 ^ r * k + (2 ^ r - 1)) + 1 := by
      rw [pow_succ']; ring_nf; omega
    have h2 : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by
      rw [pow_succ']; omega
    rw [h1, h2]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hluc : Nat.choose (2 * (2 ^ r * k + (2 ^ r - 1)) + 1) (2 * (2 ^ r - 1) + 1) % 2 =
        (Nat.choose ((2 * (2 ^ r * k + (2 ^ r - 1)) + 1) % 2) ((2 * (2 ^ r - 1) + 1) % 2) *
         Nat.choose ((2 * (2 ^ r * k + (2 ^ r - 1)) + 1) / 2) ((2 * (2 ^ r - 1) + 1) / 2)) % 2 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hmod1 : (2 * (2 ^ r * k + (2 ^ r - 1)) + 1) % 2 = 1 := by omega
    have hmod2 : (2 * (2 ^ r - 1) + 1) % 2 = 1 := by omega
    have hdiv1 : (2 * (2 ^ r * k + (2 ^ r - 1)) + 1) / 2 = 2 ^ r * k + (2 ^ r - 1) := by omega
    have hdiv2 : (2 * (2 ^ r - 1) + 1) / 2 = 2 ^ r - 1 := by omega
    rw [hmod1, hmod2, hdiv1, hdiv2, Nat.choose_self, one_mul] at hluc
    exact hluc.trans ih

/-- Unordered partitions of a finite set `U` into blocks of size `m`. -/
noncomputable def blockPartitions {V : Type*} [DecidableEq V] (U : Finset V) (m : ℕ) :
    Finset (Finset (Finset V)) :=
  open Classical in
  (U.powersetCard m).powerset.filter (fun S =>
    (S : Set (Finset V)).PairwiseDisjoint id ∧ S.biUnion id = U)

/-- Every `2^r * k`-element set has an ODD number of unordered partitions into `k` blocks of size `2^r`. -/
theorem odd_card_blockPartitions {V : Type*} [DecidableEq V] (r k : ℕ) :
    ∀ (U : Finset V), U.card = 2 ^ r * k → Odd (blockPartitions U (2 ^ r)).card := by
  classical
  induction k with
  | zero =>
    intro U hU
    have hUe : U = ∅ := Finset.card_eq_zero.mp (by simpa using hU)
    subst hUe
    have h1 : blockPartitions (∅ : Finset V) (2 ^ r) = {∅} := by
      ext S
      simp only [blockPartitions, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, _, _⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro B hB
        have hBcard := (Finset.mem_powersetCard.mp (hsub hB)).2
        have hBsub := (Finset.mem_powersetCard.mp (hsub hB)).1
        have hBe : B = ∅ := Finset.subset_empty.mp hBsub
        rw [hBe, Finset.card_empty] at hBcard
        have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        omega
      · rintro rfl
        refine ⟨Finset.empty_subset _, by simp, by simp⟩
    rw [h1, Finset.card_singleton]
    exact odd_one
  | succ k ih =>
    intro U hU
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have hUpos : 0 < U.card := by rw [hU]; nlinarith
    rcases Finset.card_pos.mp hUpos with ⟨x₀, hx₀⟩
    -- Partition `blockPartitions U (2^r)` by the unique block `B₀` containing `x₀`
    let choices := (U.erase x₀).powersetCard (2 ^ r - 1)
    have hbi : blockPartitions U (2 ^ r) =
        choices.biUnion (fun B' =>
          (blockPartitions (U \ insert x₀ B') (2 ^ r)).image (fun S' => insert (insert x₀ B') S')) := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro hS
        simp only [blockPartitions, Finset.mem_filter, Finset.mem_powerset] at hS
        rcases hS with ⟨hsub, hdisj, hunion⟩
        have hx₀_un : x₀ ∈ S.biUnion id := by rw [hunion]; exact hx₀
        rcases Finset.mem_biUnion.mp hx₀_un with ⟨B₀, hB₀S, hx₀B₀⟩
        dsimp only [id_eq] at hx₀B₀
        have hB₀sub : B₀ ⊆ U := (Finset.mem_powersetCard.mp (hsub hB₀S)).1
        have hB₀card : B₀.card = 2 ^ r := (Finset.mem_powersetCard.mp (hsub hB₀S)).2
        refine ⟨B₀.erase x₀, ?_, S.erase B₀, ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨Finset.erase_subset_erase x₀ hB₀sub, ?_⟩
          rw [Finset.card_erase_of_mem hx₀B₀, hB₀card]
        · rw [Finset.insert_erase hx₀B₀]
          simp only [blockPartitions, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_, ?_⟩
          · intro B hB
            rw [Finset.mem_powersetCard]
            have hBS : B ∈ S := Finset.mem_of_mem_erase hB
            have hBne : B ≠ B₀ := Finset.ne_of_mem_erase hB
            have hBcard := (Finset.mem_powersetCard.mp (hsub hBS)).2
            have hBsubU := (Finset.mem_powersetCard.mp (hsub hBS)).1
            have hBdisj : Disjoint B B₀ := hdisj hBS hB₀S hBne
            refine ⟨Finset.subset_sdiff.mpr ⟨hBsubU, hBdisj⟩, hBcard⟩
          · exact hdisj.subset (Finset.erase_subset B₀ S)
          · ext v
            simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff]
            constructor
            · rintro ⟨B, hB, hvB⟩
              have hBS := Finset.mem_of_mem_erase hB
              have hBne := Finset.ne_of_mem_erase hB
              exact ⟨(Finset.mem_powersetCard.mp (hsub hBS)).1 hvB,
                Finset.disjoint_left.mp (hdisj hBS hB₀S hBne) hvB⟩
            · rintro ⟨hvU, hvnot⟩
              have hv_un : v ∈ S.biUnion id := by rw [hunion]; exact hvU
              rcases Finset.mem_biUnion.mp hv_un with ⟨B, hBS, hvB⟩
              have hBne : B ≠ B₀ := fun heq => hvnot (heq ▸ hvB)
              exact ⟨B, Finset.mem_erase.mpr ⟨hBne, hBS⟩, hvB⟩
        · rw [Finset.insert_erase hx₀B₀, Finset.insert_erase hB₀S]
      · rintro ⟨B', hB', S', hS', rfl⟩
        rw [Finset.mem_powersetCard] at hB'
        simp only [blockPartitions, Finset.mem_filter, Finset.mem_powerset] at hS' ⊢
        rcases hS' with ⟨hS'sub, hS'disj, hS'un⟩
        have hx₀_not : x₀ ∉ B' := fun h => (Finset.mem_erase.mp (hB'.1 h)).1 rfl
        have hB₀sub : insert x₀ B' ⊆ U := Finset.insert_subset_iff.mpr
          ⟨hx₀, hB'.1.trans (Finset.erase_subset x₀ U)⟩
        have hB₀card : (insert x₀ B').card = 2 ^ r := by
          rw [Finset.card_insert_of_notMem hx₀_not, hB'.2]; omega
        refine ⟨?_, ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hBS'
          · exact Finset.mem_powersetCard.mpr ⟨hB₀sub, hB₀card⟩
          · have h1 := Finset.mem_powersetCard.mp (hS'sub hBS')
            exact Finset.mem_powersetCard.mpr ⟨h1.1.trans Finset.sdiff_subset, h1.2⟩
        · rw [Finset.coe_insert]
          refine Set.pairwiseDisjoint_insert.mpr ⟨hS'disj, ?_⟩
          intro B hBS' _
          have h1 := (Finset.mem_powersetCard.mp (hS'sub hBS')).1
          exact (Finset.subset_sdiff.mp h1).2.symm
        · rw [Finset.biUnion_insert, id_eq, hS'un, Finset.union_sdiff_of_subset hB₀sub]
    rw [hbi, Finset.card_biUnion]
    · have hconst : ∀ B' ∈ choices,
          ((blockPartitions (U \ insert x₀ B') (2 ^ r)).image
            (fun S' => insert (insert x₀ B') S')).card % 2 = 1 := by
        intro B' hB'
        rw [Finset.card_image_of_injOn]
        · have hB'p := Finset.mem_powersetCard.mp hB'
          have hx₀_not : x₀ ∉ B' := fun h => (Finset.mem_erase.mp (hB'p.1 h)).1 rfl
          have hB₀sub : insert x₀ B' ⊆ U := Finset.insert_subset_iff.mpr
            ⟨hx₀, hB'p.1.trans (Finset.erase_subset x₀ U)⟩
          have hcard' : (U \ insert x₀ B').card = 2 ^ r * k := by
            rw [Finset.card_sdiff_of_subset hB₀sub, Finset.card_insert_of_notMem hx₀_not, hB'p.2, hU]
            have : 2 ^ r * (k + 1) = 2 ^ r * k + 2 ^ r := by ring
            omega
          exact Nat.odd_iff.mp (ih (U \ insert x₀ B') hcard')
        · intro S₁ hS₁ S₂ hS₂ heq
          have hnot1 : insert x₀ B' ∉ S₁ := by
            intro hmem
            dsimp only [blockPartitions] at hS₁
            have hS₁' := (Finset.mem_filter.mp hS₁).1
            have hsub := (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hS₁' hmem)).1
            have hx := hsub (Finset.mem_insert_self x₀ B')
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self x₀ B')
          have hnot2 : insert x₀ B' ∉ S₂ := by
            intro hmem
            dsimp only [blockPartitions] at hS₂
            have hS₂' := (Finset.mem_filter.mp hS₂).1
            have hsub := (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hS₂' hmem)).1
            have hx := hsub (Finset.mem_insert_self x₀ B')
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self x₀ B')
          have := congrArg (fun S => S.erase (insert x₀ B')) heq
          simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
      rw [Nat.odd_iff, Finset.sum_nat_mod]
      have hsum1 : (∑ B' ∈ choices,
          ((blockPartitions (U \ insert x₀ B') (2 ^ r)).image
            (fun S' => insert (insert x₀ B') S')).card % 2) = choices.card := by
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hsum1]
      have hch : choices.card = Nat.choose (2 ^ r * k + (2 ^ r - 1)) (2 ^ r - 1) := by
        dsimp only [choices]
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx₀, hU]
        congr 1
        have : 2 ^ r * (k + 1) = 2 ^ r * k + 2 ^ r := by ring
        omega
      rw [hch]
      exact Nat.odd_iff.mp (odd_choose_pow_two_sub_one r k)
    · -- Pairwise disjointness of the `biUnion` over `B' ∈ choices`
      intro B₁ hB₁ B₂ hB₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      rcases Finset.mem_image.mp h1 with ⟨S₁, hS₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨S₂, hS₂, heq⟩
      have hmem2 : insert x₀ B₂ ∈ insert (insert x₀ B₁) S₁ := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem2 with heqB | hB₂S₁
      · have hx1 : x₀ ∉ B₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB₁).1 h)).1 rfl
        have hx2 : x₀ ∉ B₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB₂).1 h)).1 rfl
        have := congrArg (fun A => A.erase x₀) heqB
        simp only [Finset.erase_insert hx1, Finset.erase_insert hx2] at this
        exact hne this.symm
      · simp only [blockPartitions, Finset.mem_filter, Finset.mem_powerset] at hS₁
        have hsub := (Finset.mem_powersetCard.mp (hS₁.1 hB₂S₁)).1
        have hx := hsub (Finset.mem_insert_self x₀ B₂)
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self x₀ B₁)

/-! ### Part 3: Paper 2, Theorem 6.1(a) — Generalized Rédei–Pfaffian Halving -/

/-- Valid directed `m`-paths in `T` whose vertex set equals `B`. -/
def hamPathsOn {V : Type*} [Fintype V] [DecidableEq V] (T : Tournament V) (m : ℕ) (B : Finset V) :
    Finset (Fin m → V) :=
  Finset.univ.filter (fun p =>
    Finset.univ.image p = B ∧
    ∀ j : Fin (m - 1), T.adj (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) = 1)

/-- Lifting Rédei's theorem from `Fin m` to any `m`-element `Finset V`. -/
lemma odd_card_hamPathsOn {V : Type*} [Fintype V] [DecidableEq V]
    (T : Tournament V) {m : ℕ} (B : Finset V) (hB : B.card = m) :
    Odd (hamPathsOn T m B).card := by
  let e : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let TB : Tournament (Fin m) :=
    { adj := fun i j => T.adj (e i).1 (e j).1
      irrefl := fun i => T.irrefl _
      complete := fun i j hij => T.complete _ _ (fun h => hij (e.injective (Subtype.ext h))) }
  have hredei := redei_odd_hamPaths TB
  -- Bijection between `{σ : Perm (Fin m) | ∏ j, TB.adj (σ j) (σ (j+1)) = 1}` and `hamPathsOn T m B`
  let goodPerms : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun σ =>
      ∀ j : Fin (m - 1), TB.adj (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩) = 1)
  have hcard_mod : (goodPerms.card : ZMod 2) = 1 := by
    rw [← hredei]
    unfold hamPathCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · exact (Finset.prod_eq_one fun j _ => h j).symm
    · push Not at h
      rcases h with ⟨j, hj⟩
      have h0 : TB.adj (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩) = 0 := by
        generalize TB.adj (σ ⟨j.1, by omega⟩) (σ ⟨j.1 + 1, by omega⟩) = z at hj ⊢
        revert z hj; decide
      exact (Finset.prod_eq_zero (Finset.mem_univ j) h0).symm
  have hcard_eq : goodPerms.card = (hamPathsOn T m B).card := by
    refine Finset.card_bij (fun σ _ i => (e (σ i)).1) ?_ ?_ ?_
    · intro σ hσ
      simp only [goodPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [hamPathsOn, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hσ⟩
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e (σ i)).2
      · intro hv; refine ⟨σ.symm (e.symm ⟨v, hv⟩), by simp⟩
    · intro σ₁ _ σ₂ _ heq
      ext i
      have h1 := congrFun heq i
      have h2 : e (σ₁ i) = e (σ₂ i) := Subtype.ext h1
      exact congrArg Fin.val (e.injective h2)
    · intro p hp
      simp only [hamPathsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨him, hadj⟩
      have hmem : ∀ i : Fin m, p i ∈ B := fun i => by
        rw [← him]; exact Finset.mem_image_of_mem p (Finset.mem_univ i)
      let f : Fin m → Fin m := fun i => e.symm ⟨p i, hmem i⟩
      have hsurj : Function.Surjective f := by
        intro j
        have hj : (e j).1 ∈ Finset.univ.image p := by rw [him]; exact (e j).2
        rcases Finset.mem_image.mp hj with ⟨i, _, hi⟩
        refine ⟨i, ?_⟩
        dsimp only [f]
        have : (⟨p i, hmem i⟩ : B) = e j := Subtype.ext hi
        rw [this, Equiv.symm_apply_apply]
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_surjective.mpr hsurj |> fun hi => ⟨hi, hsurj⟩)
      refine ⟨σ, ?_, ?_⟩
      · simp only [goodPerms, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        have hσ_app : ∀ i : Fin m, (e (σ i)).1 = p i := fun i => by
          have h1 : σ i = f i := rfl
          rw [h1]
          dsimp only [f]
          rw [Equiv.apply_symm_apply]
        dsimp only [TB]; rw [hσ_app, hσ_app]; exact hadj j
      · funext i
        have h1 : σ i = f i := rfl
        rw [h1]; dsimp only [f]; rw [Equiv.apply_symm_apply]
  rw [← hcard_eq, Nat.odd_iff]
  have hval := congrArg ZMod.val hcard_mod
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  rw [ZMod.val_natCast, hv1] at hval
  exact hval

/-- Over `ZMod 2`, the determinant of the cross-adjacency block `L[A, B]` equals the parity
of valid directed matchings (`A ≃ B` using arcs of `T`), independent of any ordering of `A, B`. -/
lemma det_block_mod2_eq_card {V : Type*} [DecidableEq V]
    (T : Tournament V) {k : ℕ} (A B : Finset V) (eA : Fin k ≃ A) (eB : Fin k ≃ B) :
    Matrix.det (Matrix.of (fun i j : Fin k => T.adj (eA i).1 (eB j).1)) =
    (((Finset.univ : Finset (A ≃ B)).filter (fun f => ∀ x : A, T.adj x.1 (f x).1 = 1)).card : ZMod 2) := by
  classical
  rw [Matrix.det_apply]
  have hsign : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin k, T.adj (eA (σ i)).1 (eB i).1) =
      ∏ i : Fin k, T.adj (eA (σ i)).1 (eB i).1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · simp
    · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
      rw [zmod2_eq_iff_add_eq_zero]; ring
  simp_rw [Units.smul_def, Matrix.of_apply, hsign]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  let Φ : Equiv.Perm (Fin k) ≃ (A ≃ B) :=
    { toFun := fun σ => eA.symm.trans (σ.symm.trans eB)
      invFun := fun f => (eA.trans (f.trans eB.symm)).symm
      left_inv := fun σ => by ext i; simp
      right_inv := fun f => by ext x; simp }
  refine Fintype.sum_equiv Φ _ _ fun σ => ?_
  have hprod : (∏ i : Fin k, T.adj (eA (σ i)).1 (eB i).1) =
      ∏ x : A, T.adj x.1 ((Φ σ) x).1 := by
    refine Fintype.prod_equiv (σ.trans eA) _ _ fun i => ?_
    simp [Φ]
  rw [hprod]
  split_ifs with h
  · exact Finset.prod_eq_one fun x _ => h x
  · push Not at h
    rcases h with ⟨x, hx⟩
    have h0 : T.adj x.1 ((Φ σ) x).1 = 0 := by
      generalize T.adj x.1 ((Φ σ) x).1 = z at hx ⊢
      revert z hx; decide
    exact Finset.prod_eq_zero (Finset.mem_univ x) h0

/-- The canonical order-independent `𝔽₂` block determinant `det_{𝔽₂}(L[A, B])` for `|A| = |B|`. -/
noncomputable def detBlock {V : Type*} [DecidableEq V] (T : Tournament V) (A B : Finset V) : ZMod 2 :=
  if h : A.card = B.card then
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
    let eB : Fin A.card ≃ B := (Fintype.equivFinOfCardEq (by simp [h])).symm
    Matrix.det (Matrix.of (fun i j : Fin A.card => T.adj (eA i).1 (eB j).1))
  else 0

lemma detBlock_eq_det {V : Type*} [DecidableEq V] (T : Tournament V) {k : ℕ}
    (A B : Finset V) (eA : Fin k ≃ A) (eB : Fin k ≃ B) :
    detBlock T A B = Matrix.det (Matrix.of (fun i j : Fin k => T.adj (eA i).1 (eB j).1)) := by
  have hA : A.card = k := by simpa using (Fintype.card_congr eA).symm
  have hB : B.card = k := by simpa using (Fintype.card_congr eB).symm
  have hAB : A.card = B.card := hA.trans hB.symm
  unfold detBlock
  rw [dif_pos hAB]
  rw [det_block_mod2_eq_card T A B, det_block_mod2_eq_card T A B]

/-- Set of ordered `m`-part partitions of `V` into `k`-element blocks. -/
def orderedPartitions (V : Type*) [Fintype V] [DecidableEq V] (m k : ℕ) :
    Finset (Fin m → Finset V) :=
  Finset.univ.filter (fun B =>
    (∀ j : Fin m, (B j).card = k) ∧
    (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
    Finset.univ.biUnion B = Finset.univ)

/-- Unordered packings of `k` vertex-disjoint directed `m`-paths covering `V`. -/
private noncomputable def pathPackings {V : Type*} [Fintype V] [DecidableEq V] (T : Tournament V) (m : ℕ) :
    Finset (Finset (Fin m → V)) :=
  open Classical in
  Finset.univ.filter (fun P =>
    (∀ p ∈ P, Function.Injective p ∧
      ∀ j : Fin (m - 1), T.adj (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) = 1) ∧
    (P : Set (Fin m → V)).PairwiseDisjoint (fun p => Finset.univ.image p) ∧
    P.biUnion (fun p => Finset.univ.image p) = Finset.univ)

/-- Recursive path constructor along a chain of bijections `fs_j : B j ≃ B (j+1)`. -/
private def buildPath {V : Type*} {m : ℕ} (hm : 1 ≤ m) (B : Fin m → Finset V)
    (fs : ∀ j : Fin (m - 1), B ⟨j.1, by omega⟩ ≃ B ⟨j.1 + 1, by omega⟩)
    (x₀ : B ⟨0, by omega⟩) : ∀ t : ℕ, (ht : t < m) → B ⟨t, ht⟩
  | 0, _ => x₀
  | t + 1, ht => fs ⟨t, by omega⟩ (buildPath hm B fs x₀ t (by omega))

/-- **Paper 2, Theorem 6.1(a) — Generalized Rédei–Pfaffian Halving (Exact Mod-2 Congruence):**
For all `r ≥ 1`, `m = 2^r`, `k ≥ 1`, and every tournament `T` on `N = 2^r * k` vertices,
  `∑_{B₀ ⊔ ... ⊔ B_{m-1} = V, |B_j| = k} ∏_{j=0}^{m-2} det_{𝔽₂}(L[B_j, B_{j+1}]) = 1` in `𝔽₂`. -/
theorem generalized_redei_pfaffian_halving {V : Type*} [Fintype V] [DecidableEq V]
    (T : Tournament V) (r k : ℕ) (hN : Fintype.card V = 2 ^ r * k) :
    (∑ B ∈ orderedPartitions V (2 ^ r) k,
      ∏ j : Fin (2 ^ r - 1), detBlock T (B ⟨j.1, by omega⟩) (B ⟨j.1 + 1, by omega⟩)) = 1 := by
  classical
  let m := 2 ^ r
  have hm_pos : 1 ≤ m := Nat.one_le_pow r 2 (by norm_num)
  -- Step 1: `(pathPackings T m).card` is ODD by projecting onto `blockPartitions Finset.univ m`
  have hpack_odd : Odd (pathPackings T m).card := by
    let π₁ : Finset (Fin m → V) → Finset (Finset V) :=
      fun P => P.image (fun p => Finset.univ.image p)
    have hmaps : ∀ P ∈ pathPackings T m, π₁ P ∈ blockPartitions (Finset.univ : Finset V) m := by
      intro P hP
      simp only [pathPackings, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      rcases hP with ⟨hvalid, hdisj, hunion⟩
      simp only [blockPartitions, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro B hB
        rcases Finset.mem_image.mp hB with ⟨p, hpP, rfl⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ (hvalid p hpP).1, Finset.card_univ, Fintype.card_fin]
      · intro B₁ hB₁ B₂ hB₂ hne
        rcases Finset.mem_image.mp hB₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hB₂ with ⟨p₂, hp₂, rfl⟩
        have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
        exact hdisj hp₁ hp₂ hpne
      · ext v
        simp only [π₁, Finset.mem_biUnion, Finset.mem_image, id_eq]
        rw [← hunion, Finset.mem_biUnion]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, hv⟩; exact ⟨p, hp, hv⟩
        · rintro ⟨p, hp, hv⟩; exact ⟨Finset.univ.image p, ⟨p, hp, rfl⟩, hv⟩
    have hfib_sum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib_sum]
    have hfib_odd : ∀ S ∈ blockPartitions (Finset.univ : Finset V) m,
        ((pathPackings T m).filter (fun P => π₁ P = S)).card % 2 = 1 := by
      intro S hS
      simp only [blockPartitions, Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hSsub, hSdisj, hSun⟩
      -- Fiber over `S` bijects with `Π B : S, hamPathsOn T m B.1`
      let target : Finset (∀ B : S, Fin m → V) :=
        Fintype.piFinset (fun B : S => hamPathsOn T m B.1)
      have hbij : ((pathPackings T m).filter (fun P => π₁ P = S)).card = target.card := by
        refine Finset.card_bij
          (fun P hP (B : S) =>
            if h : ∃ p ∈ P, Finset.univ.image p = B.1 then Classical.choose h else fun _ => Classical.choice ⟨(Classical.choose (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (hSsub B.2)).2]; omega)))⟩)
          ?_ ?_ ?_
        · intro P hP
          rw [Finset.mem_filter] at hP
          rcases hP with ⟨hPpack, hπ⟩
          simp only [pathPackings, Finset.mem_filter, Finset.mem_univ, true_and] at hPpack
          rw [Fintype.mem_piFinset]
          intro B
          have hex : ∃ p ∈ P, Finset.univ.image p = B.1 := by
            have hBS : B.1 ∈ π₁ P := by rw [hπ]; exact B.2
            exact Finset.mem_image.mp hBS
          rw [dif_pos hex]
          have hspec := Classical.choose_spec hex
          simp only [hamPathsOn, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hspec.2, (hPpack.1 _ hspec.1).2⟩
        · intro P₁ hP₁ P₂ hP₂ heq
          rw [Finset.mem_filter] at hP₁ hP₂
          have hP₁pack := (Finset.mem_filter.mp hP₁.1).2
          have hP₂pack := (Finset.mem_filter.mp hP₂.1).2
          -- Every `p ∈ P₁` has `image p ∈ S`, and is the unique element of `P₁` with that image,
          -- so equals the chosen element for `B = image p`, which equals the chosen element in `P₂`!
          have huniq : ∀ (P : Finset (Fin m → V)),
              (P : Set (Fin m → V)).PairwiseDisjoint (fun p => Finset.univ.image p) →
              (∀ p ∈ P, Function.Injective p) →
              ∀ p₁ ∈ P, ∀ p₂ ∈ P, Finset.univ.image p₁ = Finset.univ.image p₂ → p₁ = p₂ := by
            intro P hdisj hinj p₁ hp₁ p₂ hp₂ him
            by_contra hne
            have hd := hdisj hp₁ hp₂ hne
            dsimp only [Function.onFun] at hd
            rw [him] at hd
            have hemp : Finset.univ.image p₂ = ∅ := disjoint_self.mp hd
            have hcard : (Finset.univ.image p₂).card = m := by
              rw [Finset.card_image_of_injective _ (hinj p₂ hp₂), Finset.card_univ, Fintype.card_fin]
            rw [hemp, Finset.card_empty] at hcard; omega
          ext p
          constructor
          · intro hp₁
            have hBmem : Finset.univ.image p ∈ S := by
              rw [← hP₁.2]; exact Finset.mem_image_of_mem _ hp₁
            let B : S := ⟨Finset.univ.image p, hBmem⟩
            have hex1 : ∃ q ∈ P₁, Finset.univ.image q = B.1 := ⟨p, hp₁, rfl⟩
            have hex2 : ∃ q ∈ P₂, Finset.univ.image q = B.1 := by
              have : B.1 ∈ π₁ P₂ := by rw [hP₂.2]; exact B.2
              exact Finset.mem_image.mp this
            have hfun := congrFun heq B
            simp only [dif_pos hex1, dif_pos hex2] at hfun
            have hq1 : Classical.choose hex1 = p :=
              huniq P₁ hP₁pack.2.1 (fun q hq => (hP₁pack.1 q hq).1) _ (Classical.choose_spec hex1).1 p hp₁
                (Classical.choose_spec hex1).2
            rw [hq1] at hfun
            exact hfun ▸ (Classical.choose_spec hex2).1
          · intro hp₂
            have hBmem : Finset.univ.image p ∈ S := by
              rw [← hP₂.2]; exact Finset.mem_image_of_mem _ hp₂
            let B : S := ⟨Finset.univ.image p, hBmem⟩
            have hex1 : ∃ q ∈ P₁, Finset.univ.image q = B.1 := by
              have : B.1 ∈ π₁ P₁ := by rw [hP₁.2]; exact B.2
              exact Finset.mem_image.mp this
            have hex2 : ∃ q ∈ P₂, Finset.univ.image q = B.1 := ⟨p, hp₂, rfl⟩
            have hfun := congrFun heq B
            simp only [dif_pos hex1, dif_pos hex2] at hfun
            have hq2 : Classical.choose hex2 = p :=
              huniq P₂ hP₂pack.2.1 (fun q hq => (hP₂pack.1 q hq).1) _ (Classical.choose_spec hex2).1 p hp₂
                (Classical.choose_spec hex2).2
            rw [hq2] at hfun
            exact hfun.symm ▸ (Classical.choose_spec hex1).1
        · intro f hf
          rw [Fintype.mem_piFinset] at hf
          let P : Finset (Fin m → V) := Finset.univ.image f
          refine ⟨P, ?_, ?_⟩
          · rw [Finset.mem_filter]
            have hP_pack : P ∈ pathPackings T m := by
              simp only [pathPackings, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, ?_, ?_⟩
              · intro p hp
                rcases Finset.mem_image.mp hp with ⟨B, _, rfl⟩
                have hfB := (Finset.mem_filter.mp (hf B)).2
                have hinj : Function.Injective (f B) := by
                  have hcard : (Finset.univ.image (f B)).card = (Finset.univ : Finset (Fin m)).card := by
                    rw [hfB.1, (Finset.mem_powersetCard.mp (hSsub B.2)).2, Finset.card_univ, Fintype.card_fin]
                  exact Finset.injOn_of_card_image_eq hcard |> fun h a b hab =>
                    h (Finset.mem_univ a) (Finset.mem_univ b) hab
                exact ⟨hinj, hfB.2⟩
              · intro p₁ hp₁ p₂ hp₂ hne
                rcases Finset.mem_image.mp hp₁ with ⟨B₁, _, rfl⟩
                rcases Finset.mem_image.mp hp₂ with ⟨B₂, _, rfl⟩
                have hBne : B₁.1 ≠ B₂.1 := fun h => hne (by congr 1; exact Subtype.ext h)
                dsimp only [Function.onFun]
                rw [(Finset.mem_filter.mp (hf B₁)).2.1, (Finset.mem_filter.mp (hf B₂)).2.1]
                exact hSdisj B₁.2 B₂.2 hBne
              · ext v
                simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
                have hvS : v ∈ S.biUnion id := by rw [hSun]; exact Finset.mem_univ v
                rcases Finset.mem_biUnion.mp hvS with ⟨B, hBS, hv⟩
                have hv' : v ∈ Finset.univ.image (f ⟨B, hBS⟩) := by
                  rw [(Finset.mem_filter.mp (hf ⟨B, hBS⟩)).2.1]; exact hv
                rcases Finset.mem_image.mp hv' with ⟨i, _, hi⟩
                exact ⟨f ⟨B, hBS⟩, ⟨⟨B, hBS⟩, rfl⟩, i, hi⟩
            refine ⟨hP_pack, ?_⟩
            ext B
            simp only [π₁, P, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, ⟨B', rfl⟩, rfl⟩
              rw [(Finset.mem_filter.mp (hf B')).2.1]; exact B'.2
            · intro hBS
              exact ⟨f ⟨B, hBS⟩, ⟨⟨B, hBS⟩, rfl⟩, (Finset.mem_filter.mp (hf ⟨B, hBS⟩)).2.1⟩
          · funext B
            have hex : ∃ p ∈ P, Finset.univ.image p = B.1 :=
              ⟨f B, Finset.mem_image_of_mem f (Finset.mem_univ B), (Finset.mem_filter.mp (hf B)).2.1⟩
            rw [dif_pos hex]
            have hspec := Classical.choose_spec hex
            rcases Finset.mem_image.mp hspec.1 with ⟨B', _, hBB'⟩
            have him : B'.1 = B.1 := by
              rw [← (Finset.mem_filter.mp (hf B')).2.1, hBB', hspec.2]
            have : B' = B := Subtype.ext him
            rw [← hBB', this]
      rw [hbij]
      dsimp only [target]
      rw [Fintype.card_piFinset]
      have hprod_odd : Odd (∏ B : S, (hamPathsOn T m B.1).card) := by
        rw [Nat.odd_iff, Finset.prod_nat_mod]
        have hall1 : ∀ B ∈ (Finset.univ : Finset S), (hamPathsOn T m B.1).card % 2 = 1 := by
          intro B _
          exact Nat.odd_iff.mp (odd_card_hamPathsOn T B.1 (Finset.mem_powersetCard.mp (hSsub B.2)).2)
        rw [Finset.prod_congr rfl hall1, Finset.prod_const_one]
        rfl
      exact Nat.odd_iff.mp hprod_odd
    rw [Nat.odd_iff, Finset.sum_nat_mod, Finset.sum_congr rfl hfib_odd, Finset.sum_const, smul_eq_mul, mul_one]
    exact Nat.odd_iff.mp (odd_card_blockPartitions r k Finset.univ (by simpa using hN))
  -- Step 2: Project `pathPackings T m` onto `orderedPartitions V m k` via `P ↦ (j ↦ P.image (fun p => p j))`
  let π₂ : Finset (Fin m → V) → (Fin m → Finset V) :=
    fun P j => P.image (fun p => p j)
  have hmaps₂ : ∀ P ∈ pathPackings T m, π₂ P ∈ orderedPartitions V m k := by
    intro P hP
    simp only [pathPackings, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    rcases hP with ⟨hvalid, hdisj, hunion⟩
    have hPcard : P.card = k := by
      have h1 : Fintype.card V = ∑ p ∈ P, (Finset.univ.image p).card := by
        rw [← Finset.card_univ, ← hunion, Finset.card_biUnion]
        exact fun p₁ hp₁ p₂ hp₂ hne => hdisj hp₁ hp₂ hne
      have h2 : ∀ p ∈ P, (Finset.univ.image p).card = m := fun p hp => by
        rw [Finset.card_image_of_injective _ (hvalid p hp).1, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hN] at h1
      have : m * k = P.card * m := h1
      nlinarith
    simp only [orderedPartitions, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [Finset.card_image_of_injOn]
      · exact hPcard
      · intro p₁ hp₁ p₂ hp₂ heq
        by_contra hne
        have hd := hdisj hp₁ hp₂ hne
        have hv1 : p₁ j ∈ Finset.univ.image p₁ := Finset.mem_image_of_mem p₁ (Finset.mem_univ j)
        have hv2 : p₁ j ∈ Finset.univ.image p₂ := by
          dsimp only at heq
          rw [heq]; exact Finset.mem_image_of_mem p₂ (Finset.mem_univ j)
        exact Finset.disjoint_left.mp hd hv1 hv2
    · intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨p₂, hp₂, heq⟩
      by_cases hp : p₁ = p₂
      · subst hp; exact hne ((hvalid p₁ hp₁).1 heq.symm)
      · have hd := hdisj hp₁ hp₂ hp
        exact Finset.disjoint_left.mp hd
          (Finset.mem_image_of_mem p₁ (Finset.mem_univ j₁))
          (by rw [← heq]; exact Finset.mem_image_of_mem p₂ (Finset.mem_univ j₂))
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, π₂, Finset.mem_image, iff_true]
      have hv : v ∈ P.biUnion (fun p => Finset.univ.image p) := by rw [hunion]; exact Finset.mem_univ v
      rcases Finset.mem_biUnion.mp hv with ⟨p, hp, hv'⟩
      rcases Finset.mem_image.mp hv' with ⟨j, _, rfl⟩
      exact ⟨j, p, hp, rfl⟩
  have hfib₂ := Finset.card_eq_sum_card_fiberwise hmaps₂
  have hpack_mod2 : ((pathPackings T m).card : ZMod 2) = 1 := by
    have h := Nat.odd_iff.mp hpack_odd
    have h2 : ((pathPackings T m).card : ZMod 2) = ((pathPackings T m).card % 2 : ℕ) := by
      simp [ZMod.natCast_mod]
    rw [h2, h]; simp
  rw [← hpack_mod2, hfib₂, Nat.cast_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  simp only [orderedPartitions, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  rcases hB with ⟨hBcard, hBdisj, hBun⟩
  -- For fixed `B`, the fiber bijects with `Π j : Fin (m - 1), validBijs (B j) (B (j+1))`
  let validBij (j : Fin (m - 1)) :
      Finset (B ⟨j.1, Nat.lt_of_lt_pred j.2⟩ ≃ B ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) :=
    Finset.univ.filter (fun f => ∀ x : B ⟨j.1, Nat.lt_of_lt_pred j.2⟩, T.adj x.1 (f x).1 = 1)
  let tupleSet := Fintype.piFinset validBij
  have hfib_card : ((pathPackings T m).filter (fun P => π₂ P = B)).card = tupleSet.card := by
    symm
    refine Finset.card_bij
      (fun fs _ => (Finset.univ : Finset (B ⟨0, by omega⟩)).image
        (fun x₀ i => (buildPath hm_pos B fs x₀ i.1 i.2).1))
      ?_ ?_ ?_
    · intro fs hfs
      rw [Fintype.mem_piFinset] at hfs
      have hbp_inj : ∀ (t : ℕ) (ht : t < m) (x y : B ⟨0, by omega⟩),
          buildPath hm_pos B fs x t ht = buildPath hm_pos B fs y t ht → x = y := by
        intro t
        induction t with
        | zero => intro _ _ _ h; exact h
        | succ t ih =>
          intro ht x y h
          exact ih (by omega) x y ((fs ⟨t, by omega⟩).injective h)
      have hbp_surj : ∀ (t : ℕ) (ht : t < m) (y : B ⟨t, ht⟩),
          ∃ x : B ⟨0, by omega⟩, buildPath hm_pos B fs x t ht = y := by
        intro t
        induction t with
        | zero => intro _ y; exact ⟨y, rfl⟩
        | succ t ih =>
          intro ht y
          rcases ih (by omega) ((fs ⟨t, by omega⟩).symm y) with ⟨x, hx⟩
          exact ⟨x, by dsimp only [buildPath]; rw [hx, Equiv.apply_symm_apply]⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [pathPackings, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_image.mp hp with ⟨x₀, _, rfl⟩
          refine ⟨?_, ?_⟩
          · intro i₁ i₂ heq
            by_contra hne
            have hmem2 : (buildPath hm_pos B fs x₀ i₁.1 i₁.2).1 ∈ B i₂ := by
              have hval : (buildPath hm_pos B fs x₀ i₁.1 i₁.2).1 = (buildPath hm_pos B fs x₀ i₂.1 i₂.2).1 := heq
              rw [hval]; exact (buildPath hm_pos B fs x₀ i₂.1 i₂.2).2
            exact Finset.disjoint_left.mp (hBdisj i₁ i₂ hne)
              (buildPath hm_pos B fs x₀ i₁.1 i₁.2).2 hmem2
          · intro j
            have hfj := (Finset.mem_filter.mp (hfs j)).2
            exact hfj (buildPath hm_pos B fs x₀ j.1 (by omega))
        · intro p₁ hp₁ p₂ hp₂ hne
          rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases Finset.mem_image.mp hv1 with ⟨i₁, _, rfl⟩
          rcases Finset.mem_image.mp hv2 with ⟨i₂, _, heq⟩
          by_cases hi : i₁ = i₂
          · subst hi
            have hx : x₁ = x₂ := hbp_inj i₁.1 i₁.2 x₁ x₂ (Subtype.ext heq.symm)
            exact hne (by rw [hx])
          · exact Finset.disjoint_left.mp (hBdisj i₁ i₂ hi)
              (buildPath hm_pos B fs x₁ i₁.1 i₁.2).2 (heq ▸ (buildPath hm_pos B fs x₂ i₂.1 i₂.2).2)
        · ext v
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          have hv : v ∈ Finset.univ.biUnion B := by rw [hBun]; exact Finset.mem_univ v
          rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
          rcases hbp_surj i.1 i.2 ⟨v, hvi⟩ with ⟨x₀, hx₀⟩
          exact ⟨fun t => (buildPath hm_pos B fs x₀ t.1 t.2).1, ⟨x₀, rfl⟩, i, congrArg Subtype.val hx₀⟩
      · funext i
        ext v
        simp only [π₂, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨x₀, rfl⟩, rfl⟩; exact (buildPath hm_pos B fs x₀ i.1 i.2).2
        · intro hv
          rcases hbp_surj i.1 i.2 ⟨v, hv⟩ with ⟨x₀, hx₀⟩
          exact ⟨fun t => (buildPath hm_pos B fs x₀ t.1 t.2).1, ⟨x₀, rfl⟩, congrArg Subtype.val hx₀⟩
    · intro fs₁ hfs₁ fs₂ hfs₂ heq
      rw [Fintype.mem_piFinset] at hfs₁ hfs₂
      funext j
      ext x
      have hbp_surj₁ : ∀ (t : ℕ) (ht : t < m) (y : B ⟨t, ht⟩),
          ∃ x₀ : B ⟨0, by omega⟩, buildPath hm_pos B fs₁ x₀ t ht = y := by
        intro t
        induction t with
        | zero => intro _ y; exact ⟨y, rfl⟩
        | succ t ih =>
          intro ht y
          rcases ih (by omega) ((fs₁ ⟨t, by omega⟩).symm y) with ⟨x₀, hx₀⟩
          exact ⟨x₀, by dsimp only [buildPath]; rw [hx₀, Equiv.apply_symm_apply]⟩
      rcases hbp_surj₁ j.1 (by omega) x with ⟨x₀, hx₀⟩
      have hmem : (fun i : Fin m => (buildPath hm_pos B fs₁ x₀ i.1 i.2).1) ∈
          (Finset.univ : Finset (B ⟨0, by omega⟩)).image
            (fun y₀ i => (buildPath hm_pos B fs₂ y₀ i.1 i.2).1) := by
        rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x₀)
      rcases Finset.mem_image.mp hmem with ⟨y₀, _, hy₀⟩
      have hstep0 : buildPath hm_pos B fs₂ y₀ j.1 (by omega) = x := by
        apply Subtype.ext
        have := congrFun hy₀ ⟨j.1, by omega⟩
        rw [this]; exact congrArg Subtype.val hx₀
      have hstep1 := congrFun hy₀ ⟨j.1 + 1, by omega⟩
      dsimp only [buildPath] at hstep1
      rw [hstep0, hx₀] at hstep1
      exact hstep1.symm
    · intro P hP
      rw [Finset.mem_filter] at hP
      rcases hP with ⟨hPpack, hπ⟩
      simp only [pathPackings, Finset.mem_filter, Finset.mem_univ, true_and] at hPpack
      have hex_p : ∀ (i : Fin m) (x : B i), ∃ p ∈ P, p i = x.1 := by
        intro i x
        have hx : x.1 ∈ π₂ P i := by rw [hπ]; exact x.2
        exact Finset.mem_image.mp hx
      have huniq_p : ∀ (i : Fin m), ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ i = p₂ i → p₁ = p₂ := by
        intro i p₁ hp₁ p₂ hp₂ heq
        by_contra hne
        exact Finset.disjoint_left.mp (hPpack.2.1 hp₁ hp₂ hne)
          (Finset.mem_image_of_mem p₁ (Finset.mem_univ i))
          (by rw [heq]; exact Finset.mem_image_of_mem p₂ (Finset.mem_univ i))
      have hmemB : ∀ p ∈ P, ∀ (i : Fin m), p i ∈ B i := fun p hp i => by
        have : p i ∈ π₂ P i := Finset.mem_image_of_mem _ hp
        rwa [hπ] at this
      let fs : ∀ j : Fin (m - 1), B ⟨j.1, by omega⟩ ≃ B ⟨j.1 + 1, by omega⟩ := fun j =>
        { toFun := fun x =>
            ⟨(Classical.choose (hex_p ⟨j.1, by omega⟩ x)) ⟨j.1 + 1, by omega⟩,
              hmemB _ (Classical.choose_spec (hex_p ⟨j.1, by omega⟩ x)).1 _⟩
          invFun := fun y =>
            ⟨(Classical.choose (hex_p ⟨j.1 + 1, by omega⟩ y)) ⟨j.1, by omega⟩,
              hmemB _ (Classical.choose_spec (hex_p ⟨j.1 + 1, by omega⟩ y)).1 _⟩
          left_inv := fun x => by
            apply Subtype.ext
            let p := Classical.choose (hex_p ⟨j.1, by omega⟩ x)
            have hp := Classical.choose_spec (hex_p ⟨j.1, by omega⟩ x)
            let y : B ⟨j.1 + 1, by omega⟩ := ⟨p ⟨j.1 + 1, by omega⟩, hmemB p hp.1 _⟩
            let q := Classical.choose (hex_p ⟨j.1 + 1, by omega⟩ y)
            have hq := Classical.choose_spec (hex_p ⟨j.1 + 1, by omega⟩ y)
            have hpq : q = p := huniq_p ⟨j.1 + 1, by omega⟩ q hq.1 p hp.1 hq.2
            have hp2 : p ⟨j.1, by omega⟩ = x.1 := hp.2
            show q ⟨j.1, by omega⟩ = x.1
            rw [hpq, hp2]
          right_inv := fun y => by
            apply Subtype.ext
            let p := Classical.choose (hex_p ⟨j.1 + 1, by omega⟩ y)
            have hp := Classical.choose_spec (hex_p ⟨j.1 + 1, by omega⟩ y)
            let x : B ⟨j.1, by omega⟩ := ⟨p ⟨j.1, by omega⟩, hmemB p hp.1 _⟩
            let q := Classical.choose (hex_p ⟨j.1, by omega⟩ x)
            have hq := Classical.choose_spec (hex_p ⟨j.1, by omega⟩ x)
            have hpq : q = p := huniq_p ⟨j.1, by omega⟩ q hq.1 p hp.1 hq.2
            have hp2 : p ⟨j.1 + 1, by omega⟩ = y.1 := hp.2
            show q ⟨j.1 + 1, by omega⟩ = y.1
            rw [hpq, hp2] }
      have hbp_eq : ∀ p, ∀ (hp : p ∈ P), ∀ (t : ℕ) (ht : t < m),
          (buildPath hm_pos B fs ⟨p ⟨0, by omega⟩, hmemB p hp _⟩ t ht).1 = p ⟨t, ht⟩ := by
        intro p hp t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          dsimp only [buildPath, fs, Equiv.coe_fn_mk]
          let x := buildPath hm_pos B fs ⟨p ⟨0, by omega⟩, hmemB p hp _⟩ t (by omega)
          have hx : x.1 = p ⟨t, by omega⟩ := ih (by omega)
          let q := Classical.choose (hex_p ⟨t, by omega⟩ x)
          have hq := Classical.choose_spec (hex_p ⟨t, by omega⟩ x)
          have hqp : q = p := huniq_p ⟨t, by omega⟩ q hq.1 p hp (hq.2.trans hx)
          exact congrArg (fun r => r ⟨t + 1, ht⟩) hqp
      refine ⟨fs, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        simp only [validBij, Finset.mem_filter, Finset.mem_univ, true_and]
        intro x
        let p := Classical.choose (hex_p ⟨j.1, by omega⟩ x)
        have hp := Classical.choose_spec (hex_p ⟨j.1, by omega⟩ x)
        have hp2 : p ⟨j.1, by omega⟩ = x.1 := hp.2
        show T.adj x.1 (p ⟨j.1 + 1, by omega⟩) = 1
        rw [← hp2]
        exact (hPpack.1 p hp.1).2 j
      · ext p
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x₀, rfl⟩
          let q := Classical.choose (hex_p ⟨0, by omega⟩ x₀)
          have hq := Classical.choose_spec (hex_p ⟨0, by omega⟩ x₀)
          have heq : (fun i : Fin m => (buildPath hm_pos B fs x₀ i.1 i.2).1) = q := by
            funext i
            have hx₀_eq : x₀ = ⟨q ⟨0, by omega⟩, hmemB q hq.1 _⟩ := Subtype.ext hq.2.symm
            rw [hx₀_eq]
            exact hbp_eq q hq.1 i.1 i.2
          rw [heq]; exact hq.1
        · intro hp
          refine ⟨⟨p ⟨0, by omega⟩, hmemB p hp _⟩, ?_⟩
          funext i; exact hbp_eq p hp i.1 i.2
  rw [hfib_card]
  dsimp only [tupleSet]
  rw [Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : (B ⟨j.1, by omega⟩).card = k := hBcard _
  have h2 : (B ⟨j.1 + 1, by omega⟩).card = k := hBcard _
  let e1 : Fin k ≃ B ⟨j.1, by omega⟩ := (Fintype.equivFinOfCardEq (by simp [h1])).symm
  let e2 : Fin k ≃ B ⟨j.1 + 1, by omega⟩ := (Fintype.equivFinOfCardEq (by simp [h2])).symm
  rw [detBlock_eq_det T _ _ e1 e2, det_block_mod2_eq_card T _ _ e1 e2]

/-- Existence form of Paper 2, Theorem 6.1(a):
Every tournament on `2^r * k` vertices admits an ordered partition `B : Fin (2^r) → Finset V`
into `k`-element blocks with every consecutive `k × k` block `L[B_j, B_{j+1}]` invertible over `𝔽₂`. -/
theorem exists_invertible_chain_partition {V : Type*} [Fintype V] [DecidableEq V]
    (T : Tournament V) (r k : ℕ) (hN : Fintype.card V = 2 ^ r * k) :
    ∃ B : Fin (2 ^ r) → Finset V,
      (∀ j, (B j).card = k) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
      Finset.univ.biUnion B = Finset.univ ∧
      (∀ j : Fin (2 ^ r - 1), detBlock T (B ⟨j.1, by omega⟩) (B ⟨j.1 + 1, by omega⟩) = 1) := by
  have hsum := generalized_redei_pfaffian_halving T r k hN
  have hex : ∃ B ∈ orderedPartitions V (2 ^ r) k,
      (∏ j : Fin (2 ^ r - 1), detBlock T (B ⟨j.1, by omega⟩) (B ⟨j.1 + 1, by omega⟩)) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero hall] at hsum
    exact zero_ne_one hsum
  rcases hex with ⟨B, hB, hprod⟩
  simp only [orderedPartitions, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  refine ⟨B, hB.1, hB.2.1, hB.2.2, fun j => ?_⟩
  have hne : detBlock T (B ⟨j.1, by omega⟩) (B ⟨j.1 + 1, by omega⟩) ≠ 0 := by
    intro h0
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  generalize detBlock T (B ⟨j.1, by omega⟩) (B ⟨j.1 + 1, by omega⟩) = z at hne ⊢
  revert z hne; decide

/-- **Paper 2, Lemma 3.2 — Pfaffian-Halving Lemma mod 2:**
Every tournament on `2k` vertices admits a balanced partition `V = A ⊔ B` (`|A| = |B| = k`)
such that `L[A, B]` is invertible over `𝔽₂`. -/
theorem pfaffian_halving_mod2 {V : Type*} [Fintype V] [DecidableEq V]
    (T : Tournament V) (k : ℕ) (hN : Fintype.card V = 2 * k) :
    ∃ A B : Finset V,
      A.card = k ∧ B.card = k ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      detBlock T A B = 1 := by
  rcases exists_invertible_chain_partition T 1 k (by simpa using hN) with
    ⟨P, hcard, hdisj, hunion, hdet⟩
  refine ⟨P 0, P 1, hcard 0, hcard 1, hdisj 0 1 (by decide), ?_, hdet ⟨0, by decide⟩⟩
  ext v
  have hv : v ∈ Finset.univ.biUnion P := by rw [hunion]; exact Finset.mem_univ v
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
  fin_cases i
  · left; exact hvi
  · right; exact hvi

/-! ### Part 4: Paper 2, Theorem 6.1(b) — All-`k` Disjoint Bases on `N = 4(k + 2)` -/

/-- Helper: given an invertible `m × m` matrix `M` over `ZMod 2` (`m ≥ 1`), deleting an element
from `supp(M⁻¹ *ᵥ 1)` yields columns that are linearly independent together with `1`. -/
private lemma cols_and_ones_linIndep {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) (hdet : M.det = 1) :
    ∃ j₀ : Fin m, ∀ (S : Finset (Fin m)), j₀ ∉ S →
      ∀ (c : Fin m → ZMod 2) (c₀ : ZMod 2),
        (∀ j, j ∉ S → c j = 0) →
        (M *ᵥ c + c₀ • (fun _ : Fin m => (1 : ZMod 2)) = 0) →
        (∀ j, c j = 0) ∧ c₀ = 0 := by
  have hunit : IsUnit M.det := by rw [hdet]; exact isUnit_one
  let x : Fin m → ZMod 2 := M⁻¹ *ᵥ (fun _ => 1)
  have hMx : M *ᵥ x = fun _ => 1 := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, Matrix.mulVec_zero] at hMx
    have h0 := congrFun hMx ⟨0, hm⟩
    exact zero_ne_one h0
  have hex : ∃ j₀ : Fin m, x j₀ ≠ 0 := Function.ne_iff.mp hx_ne
  rcases hex with ⟨j₀, hj₀⟩
  refine ⟨j₀, fun S hj₀S c c₀ hcS hrel => ?_⟩
  have hinj : ∀ u v : Fin m → ZMod 2, M *ᵥ u = M *ᵥ v → u = v := by
    intro u v huv
    have h1 := congrArg (M⁻¹ *ᵥ ·) huv
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] using h1
  have hc0_cases : c₀ = 0 ∨ c₀ = 1 := by clear hrel; revert c₀; decide
  rcases hc0_cases with rfl | rfl
  · simp only [zero_smul, add_zero] at hrel
    have hc0 : c = 0 := hinj c 0 (by simpa using hrel)
    exact ⟨fun j => congrFun hc0 j, rfl⟩
  · simp only [one_smul] at hrel
    have hMc : M *ᵥ c = fun _ => 1 := by
      funext i
      have hi := congrFun hrel i
      exact (zmod2_eq_iff_add_eq_zero _ _).mpr hi
    have hcx : c = x := hinj c x (hMc.trans hMx.symm)
    have h0 : c j₀ = 0 := hcS j₀ hj₀S
    rw [hcx] at h0
    exact absurd h0 hj₀

/-- Linear algebra helper: if a `m × k` matrix `A` over `ZMod 2` has linearly independent columns,
then there exists a `k`-subset of rows `I ⊆ Fin m` such that `A[I, ·]` is invertible (`det = 1`). -/
private lemma exists_invertible_row_subset {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) (ZMod 2))
    (hcol : LinearIndependent (ZMod 2) (fun j : Fin k => fun i : Fin m => A i j)) :
    ∃ (I : Finset (Fin m)) (eI : Fin k ≃ I),
      Matrix.det (fun a b : Fin k => A (eI a).1 b) = 1 := by
  classical
  -- The `k` columns are linearly independent, so `rank(A) = k`, hence `rank(Aᵀ) = k`.
  -- Therefore the row vectors `r_i = fun j => A i j` span `(Fin k → ZMod 2)`!
  have hspan : Submodule.span (ZMod 2) (Set.range (fun i : Fin m => fun j : Fin k => A i j)) = ⊤ := by
    -- Equivalently, `A.mulVecLin : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)` is injective,
    -- so its dual / transpose `Aᵀ.mulVecLin` is surjective!
    rw [eq_top_iff]
    intro v _
    -- Suppose `v ∉ span(rows)`. By dual functional / finrank, `span(rows)` has dim = k?
    -- Direct proof: `rank(Aᵀ) = rank(A) = k = finrank(Fin k → ZMod 2)`.
    have hinj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hlin : ∑ j : Fin k, c j • (fun i : Fin m => A i j) = 0 := by
        funext i
        have hi := congrFun hc i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
      exact funext (Fintype.linearIndependent_iff.mp hcol c hlin)
    have hrankA : A.rank = k := by
      rw [Matrix.rank, ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective A.mulVecLin hinj)]
      simp
    have hrankAt : Aᵀ.rank = k := by
      rw [Matrix.rank_transpose, hrankA]
    have hrange : LinearMap.range Aᵀ.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.rank, hrankAt]
      simp
    have hv : v ∈ LinearMap.range Aᵀ.mulVecLin := by rw [hrange]; trivial
    rcases hv with ⟨u, hu⟩
    have hv_eq : v = ∑ i : Fin m, u i • (fun j : Fin k => A i j) := by
      rw [← hu]
      funext j
      simp [dotProduct, Matrix.vecMul, mul_comm]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Extract a subset `t ⊆ range(rows)` forming a basis of `Fin k → ZMod 2`
  rcases exists_linearIndependent (ZMod 2) (Set.range (fun i : Fin m => fun j : Fin k => A i j)) with
    ⟨t, ht_sub, ht_span, ht_ind⟩
  have ht_top : Submodule.span (ZMod 2) t = ⊤ := by rw [ht_span, hspan]
  have hpre : ∀ x : t, ∃ i : Fin m, (fun j => A i j) = x.1 := fun x => ht_sub x.2
  let idx : t → Fin m := fun x => Classical.choose (hpre x)
  have hidx_eq : ∀ x : t, (fun j => A (idx x) j) = x.1 := fun x => Classical.choose_spec (hpre x)
  have hidx_inj : Function.Injective idx := by
    intro x₁ x₂ heq
    apply Subtype.ext
    rw [← hidx_eq x₁, ← hidx_eq x₂, heq]
  let I : Finset (Fin m) := (Finset.univ : Finset t).image idx
  have hI_card : I.card = k := by
    let b : Module.Basis t (ZMod 2) (Fin k → ZMod 2) :=
      Module.Basis.mk ht_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_top])
    have ht_card : Fintype.card t = k := by
      have h1 := Module.finrank_eq_card_basis b
      rw [Module.finrank_pi, Fintype.card_fin] at h1
      exact h1.symm
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, ht_card]
  let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq (by simp [hI_card])).symm
  refine ⟨I, eI, ?_⟩
  let B : Matrix (Fin k) (Fin k) (ZMod 2) := fun a b => A (eI a).1 b
  have hrows_ind : LinearIndependent (ZMod 2) (fun a : Fin k => B a) := by
    have hmem_t : ∀ a : Fin k, ∃ x : t, idx x = (eI a).1 := by
      intro a
      rcases Finset.mem_image.mp (eI a).2 with ⟨x, _, hxeq⟩
      exact ⟨x, hxeq⟩
    let φ : Fin k → t := fun a => Classical.choose (hmem_t a)
    have hφ_eq : ∀ a : Fin k, idx (φ a) = (eI a).1 := fun a => Classical.choose_spec (hmem_t a)
    have hφ_inj : Function.Injective φ := by
      intro a₁ a₂ heq
      have h1 : (eI a₁).1 = (eI a₂).1 := by rw [← hφ_eq a₁, ← hφ_eq a₂, heq]
      exact eI.injective (Subtype.ext h1)
    have hB_eq : (fun a : Fin k => B a) = (fun x : t => x.1) ∘ φ := by
      funext a
      dsimp only [B, Function.comp]
      rw [← hφ_eq a, hidx_eq (φ a)]
    rw [hB_eq]
    exact ht_ind.comp φ hφ_inj
  have hdet_ne : B.det ≠ 0 := by
    intro h0
    have h0' : Bᵀ.det = 0 := by rw [Matrix.det_transpose, h0]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0' with ⟨c, hc_ne, hc0⟩
    have hlin : ∑ a : Fin k, c a • B a = 0 := by
      funext b
      have hb := congrFun hc0 b
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hb
    have hcz := Fintype.linearIndependent_iff.mp hrows_ind c hlin
    exact hc_ne (funext hcz)
  generalize B.det = z at hdet_ne ⊢
  revert z hdet_ne; decide

/-- **Paper 2, Theorem 6.1(b) — All-`k` Disjoint Bases on `N = 4(k + 2)`:**
For every `k ≥ 1` and every tournament `T` on `N = 4(k + 2)` vertices, there exists a
`k`-subset `B₀ ⊂ V`, a reference vertex `r ∈ B₀`, and two disjoint `k`-subsets `S₁, S₂ ⊆ V \ B₀`
such that both `S₁` and `S₂` are bases of the `𝔽₂`-linear matroid `[E_{B₀, r} | 1]`
(where `E_{p, a} = T.adj p a + T.adj p r` for `a ∈ B₀ \ {r}`). -/
theorem all_k_disjoint_bases {V : Type*} [Fintype V] [DecidableEq V]
    (T : Tournament V) {k : ℕ} (hk : 1 ≤ k) (hN : Fintype.card V = 4 * (k + 2)) :
    ∃ (B₀ S₁ S₂ : Finset V) (r : B₀),
      B₀.card = k ∧ S₁.card = k ∧ S₂.card = k ∧
      Disjoint B₀ S₁ ∧ Disjoint B₀ S₂ ∧ Disjoint S₁ S₂ ∧
      let rowVec (p : V) (col : B₀) : ZMod 2 :=
        if col = r then 1 else T.adj p col.1 + T.adj p r.1
      (∃ e₁ : Fin k ≃ S₁, ∃ eB : Fin k ≃ B₀,
        Matrix.det (fun i j : Fin k => rowVec (e₁ i).1 (eB j)) = 1) ∧
      (∃ e₂ : Fin k ≃ S₂, ∃ eB : Fin k ≃ B₀,
        Matrix.det (fun i j : Fin k => rowVec (e₂ i).1 (eB j)) = 1) := by
  classical
  -- Step 1: Apply Theorem 6.1(a) with `r = 2` (`2^2 = 4`, block size `k + 2`)
  rcases exists_invertible_chain_partition T 2 (k + 2) (by simpa using hN) with
    ⟨P, hcard, hdisj, _, hdet⟩
  -- Let `A = L[P 0, P 1]` and `C = L[P 1, P 2]ᵀ`, both `(k+2) × (k+2)` invertible over `ZMod 2`
  let m := k + 2
  have hm : 0 < m := by omega
  let e0 : Fin m ≃ P 0 := (Fintype.equivFinOfCardEq (by simp [m, hcard 0])).symm
  let e1 : Fin m ≃ P 1 := (Fintype.equivFinOfCardEq (by simp [m, hcard 1])).symm
  let e2 : Fin m ≃ P 2 := (Fintype.equivFinOfCardEq (by simp [m, hcard 2])).symm
  let A : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => T.adj (e0 i).1 (e1 j).1
  let C' : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => T.adj (e1 i).1 (e2 j).1
  let C : Matrix (Fin m) (Fin m) (ZMod 2) := C'ᵀ
  have hdetA : A.det = 1 := by
    have h : detBlock T (P 0) (P 1) = 1 := hdet ⟨0, by decide⟩
    rw [detBlock_eq_det T (P 0) (P 1) e0 e1] at h
    exact h
  have hdetC : C.det = 1 := by
    have h : detBlock T (P 1) (P 2) = 1 := hdet ⟨1, by decide⟩
    rw [detBlock_eq_det T (P 1) (P 2) e1 e2] at h
    dsimp only [C]
    rw [Matrix.det_transpose]
    exact h
  -- Step 2: Pick `j₁ ∈ supp(A⁻¹ 1)` and `j₃ ∈ supp(C⁻¹ 1)` inside `Fin m` (indexing `P 1`)
  rcases cols_and_ones_linIndep hm A hdetA with ⟨j₁, hj₁⟩
  rcases cols_and_ones_linIndep hm C hdetC with ⟨j₃, hj₃⟩
  -- Pick a 2-element drop set `D ⊆ Fin m` containing `{j₁, j₃}`
  have hex_drop : ∃ D : Finset (Fin m), D.card = 2 ∧ j₁ ∈ D ∧ j₃ ∈ D := by
    by_cases h13 : j₁ = j₃
    · subst h13
      have hex_other : ∃ j' : Fin m, j' ≠ j₁ := by
        by_cases h0 : j₁ = ⟨0, hm⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; simp at h⟩
        · exact ⟨⟨0, hm⟩, fun h => h0 h.symm⟩
      rcases hex_other with ⟨j', hj'⟩
      refine ⟨{j₁, j'}, Finset.card_pair hj'.symm, by simp, by simp⟩
    · exact ⟨{j₁, j₃}, Finset.card_pair h13, by simp, by simp⟩
  rcases hex_drop with ⟨D, hDcard, hj₁D, hj₃D⟩
  -- Define `K_idx = univ \ D` (size `k`) and `B₀ = K_idx.image (fun j => (e1 j).1)`
  let K_idx : Finset (Fin m) := Finset.univ \ D
  have hKcard : K_idx.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin, hDcard]
    omega
  have hj₁K : j₁ ∉ K_idx := by simp [K_idx, hj₁D]
  have hj₃K : j₃ ∉ K_idx := by simp [K_idx, hj₃D]
  let B₀ : Finset V := K_idx.image (fun j => (e1 j).1)
  have hB₀card : B₀.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b hab => e1.injective (Subtype.ext hab)), hKcard]
  have hB₀sub : B₀ ⊆ P 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact (e1 j).2
  -- Pick a reference vertex `r ∈ B₀` (since `k ≥ 1`)
  have hB₀pos : 0 < B₀.card := by omega
  rcases Finset.card_pos.mp hB₀pos with ⟨r_val, hr_mem⟩
  let r : B₀ := ⟨r_val, hr_mem⟩
  -- Equivalence `eB : Fin k ≃ B₀` via `K_idx`
  let eK : Fin k ≃ K_idx := (Fintype.equivFinOfCardEq (by simp [hKcard])).symm
  let eB : Fin k ≃ B₀ :=
    { toFun := fun a => ⟨(e1 (eK a).1).1, Finset.mem_image_of_mem _ (eK a).2⟩
      invFun := fun b =>
        have h : ∃ j ∈ K_idx, (e1 j).1 = b.1 := Finset.mem_image.mp b.2
        eK.symm ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      left_inv := fun a => by
        dsimp only
        have h : ∃ j ∈ K_idx, (e1 j).1 = (e1 (eK a).1).1 := ⟨(eK a).1, (eK a).2, rfl⟩
        have hspec := Classical.choose_spec h
        have hjeq : Classical.choose h = (eK a).1 := e1.injective (Subtype.ext hspec.2)
        have : (⟨Classical.choose h, hspec.1⟩ : K_idx) = eK a := Subtype.ext hjeq
        rw [this, Equiv.symm_apply_apply]
      right_inv := fun b => by
        dsimp only
        apply Subtype.ext
        have h : ∃ j ∈ K_idx, (e1 j).1 = b.1 := Finset.mem_image.mp b.2
        have hspec := Classical.choose_spec h
        rw [Equiv.apply_symm_apply]
        exact hspec.2 }
  let rowVec (p : V) (col : B₀) : ZMod 2 :=
    if col = r then 1 else T.adj p col.1 + T.adj p r.1
  -- Show the `k` columns of `rowVec` restricted to `P 0` are linearly independent!
  have hcol0 : LinearIndependent (ZMod 2)
      (fun a : Fin k => fun i : Fin m => rowVec (e0 i).1 (eB a)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let a_r : Fin k := eB.symm r
    -- Expand `∑ a, g a • rowVec (e0 i) (eB a) = 0` in terms of columns of `A` and `1`:
    let c : Fin m → ZMod 2 := fun j =>
      if h : j ∈ K_idx then
        let a := eK.symm ⟨j, h⟩
        if a = a_r then ∑ b ∈ Finset.univ.erase a_r, g b else g a
      else 0
    have hcK : ∀ j, j ∉ K_idx → c j = 0 := fun j hj => by simp [c, hj]
    have hrel : A *ᵥ c + g a_r • (fun _ : Fin m => (1 : ZMod 2)) = 0 := by
      funext i
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, Matrix.mulVec, dotProduct]
      rw [← hi]
      -- Split `∑ j : Fin m, A i j * c j` over `K_idx`
      have hsumK : (∑ j : Fin m, A i j * c j) =
          ∑ a : Fin k, A i (eK a).1 * (if a = a_r then ∑ b ∈ Finset.univ.erase a_r, g b else g a) := by
        rw [← Finset.sum_subset (Finset.subset_univ K_idx) (fun j _ hj => by simp [hcK j hj])]
        rw [← Finset.sum_coe_sort K_idx]
        refine (Fintype.sum_equiv eK _ _ fun a => ?_).symm
        simp [c, (eK a).2]
      rw [hsumK]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a_r), ← Finset.add_sum_erase _ _ (Finset.mem_univ a_r)]
      have hAr : A i (eK a_r).1 = T.adj (e0 i).1 r.1 := by
        dsimp only [A]
        have : (e1 (eK a_r).1).1 = r.1 := by
          have := congrArg Subtype.val (Equiv.apply_symm_apply eB r)
          simpa [a_r, eB] using this
        rw [this]
      simp only [↓reduceIte, hAr]
      have hrr : rowVec (e0 i).1 (eB a_r) = 1 := by simp [rowVec, a_r]
      rw [hrr, mul_one]
      have hother_sum :
          (∑ b ∈ Finset.univ.erase a_r, g b * rowVec (e0 i).1 (eB b)) =
          (∑ b ∈ Finset.univ.erase a_r, A i (eK b).1 * g b) +
          T.adj (e0 i).1 r.1 * (∑ b ∈ Finset.univ.erase a_r, g b) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne : eB b ≠ r := fun h => (Finset.ne_of_mem_erase hb) (eB.injective (by simpa [a_r] using h))
        dsimp only [rowVec]
        rw [if_neg hne]
        dsimp only [A, eB, Equiv.coe_fn_mk]
        ring
      have hrest :
          (∑ b ∈ Finset.univ.erase a_r,
            A i (eK b).1 * (if b = a_r then ∑ x ∈ Finset.univ.erase a_r, g x else g b)) =
          ∑ b ∈ Finset.univ.erase a_r, A i (eK b).1 * g b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp [Finset.ne_of_mem_erase hb]
      rw [hother_sum, hrest]
      ring
    have hzero := hj₁ K_idx hj₁K c (g a_r) hcK hrel
    intro a
    by_cases ha : a = a_r
    · subst ha; exact hzero.2
    · have hca := hzero.1 (eK a).1
      simpa [c, (eK a).2, ha] using hca
  -- Show the `k` columns of `rowVec` restricted to `P 2` are ALSO linearly independent!
  have hcol2 : LinearIndependent (ZMod 2)
      (fun a : Fin k => fun i : Fin m => rowVec (e2 i).1 (eB a)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let a_r : Fin k := eB.symm r
    let c : Fin m → ZMod 2 := fun j =>
      if h : j ∈ K_idx then
        let a := eK.symm ⟨j, h⟩
        if a = a_r then ∑ b ∈ Finset.univ.erase a_r, g b else g a
      else 0
    have hcK : ∀ j, j ∉ K_idx → c j = 0 := fun j hj => by simp [c, hj]
    -- Key relation: for `u ∈ P 2` and `v ∈ P 1`, `u ≠ v` so `T.adj u v = 1 + T.adj v u = 1 + C[u, v]`!
    -- Even better: `T.adj u v + T.adj u r = (1 + C[u, v]) + (1 + C[u, r]) = C[u, v] + C[u, r]` in `ZMod 2`!!
    have hdiffC : ∀ (i : Fin m) (j₁' j₂' : Fin m),
        T.adj (e2 i).1 (e1 j₁').1 + T.adj (e2 i).1 (e1 j₂').1 = C i j₁' + C i j₂' := by
      intro i j₁' j₂'
      have hne1 : (e2 i).1 ≠ (e1 j₁').1 := fun h =>
        Finset.disjoint_left.mp (hdisj 2 1 (by decide)) (e2 i).2 (h ▸ (e1 j₁').2)
      have hne2 : (e2 i).1 ≠ (e1 j₂').1 := fun h =>
        Finset.disjoint_left.mp (hdisj 2 1 (by decide)) (e2 i).2 (h ▸ (e1 j₂').2)
      have hc1 := T.complete _ _ hne1
      have hc2 := T.complete _ _ hne2
      dsimp only [C, C', Matrix.transpose_apply]
      rw [zmod2_eq_iff_add_eq_zero]
      calc (T.adj (e2 i).1 (e1 j₁').1 + T.adj (e2 i).1 (e1 j₂').1) +
            (T.adj (e1 j₁').1 (e2 i).1 + T.adj (e1 j₂').1 (e2 i).1)
          = (T.adj (e2 i).1 (e1 j₁').1 + T.adj (e1 j₁').1 (e2 i).1) +
            (T.adj (e2 i).1 (e1 j₂').1 + T.adj (e1 j₂').1 (e2 i).1) := by ring
        _ = 1 + 1 := by rw [hc1, hc2]
        _ = 0 := zmod2_add_self 1
    have hrel : C *ᵥ c + g a_r • (fun _ : Fin m => (1 : ZMod 2)) = 0 := by
      funext i
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, Matrix.mulVec, dotProduct]
      rw [← hi]
      have hsumK : (∑ j : Fin m, C i j * c j) =
          ∑ a : Fin k, C i (eK a).1 * (if a = a_r then ∑ b ∈ Finset.univ.erase a_r, g b else g a) := by
        rw [← Finset.sum_subset (Finset.subset_univ K_idx) (fun j _ hj => by simp [hcK j hj])]
        rw [← Finset.sum_coe_sort K_idx]
        refine (Fintype.sum_equiv eK _ _ fun a => ?_).symm
        simp [c, (eK a).2]
      rw [hsumK]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a_r), ← Finset.add_sum_erase _ _ (Finset.mem_univ a_r)]
      simp only [↓reduceIte]
      have hrr : rowVec (e2 i).1 (eB a_r) = 1 := by simp [rowVec, a_r]
      rw [hrr, mul_one]
      have hr_val_eq : (e1 (eK a_r).1).1 = r.1 := by
        have := congrArg Subtype.val (Equiv.apply_symm_apply eB r)
        simpa [a_r, eB] using this
      have hother_sum :
          (∑ b ∈ Finset.univ.erase a_r, g b * rowVec (e2 i).1 (eB b)) =
          (∑ b ∈ Finset.univ.erase a_r, C i (eK b).1 * g b) +
          C i (eK a_r).1 * (∑ b ∈ Finset.univ.erase a_r, g b) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne : eB b ≠ r := fun h => (Finset.ne_of_mem_erase hb) (eB.injective (by simpa [a_r] using h))
        dsimp only [rowVec]
        rw [if_neg hne]
        dsimp only [eB, Equiv.coe_fn_mk]
        rw [← hr_val_eq, hdiffC i (eK b).1 (eK a_r).1]
        ring
      have hrest :
          (∑ b ∈ Finset.univ.erase a_r,
            C i (eK b).1 * (if b = a_r then ∑ x ∈ Finset.univ.erase a_r, g x else g b)) =
          ∑ b ∈ Finset.univ.erase a_r, C i (eK b).1 * g b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp [Finset.ne_of_mem_erase hb]
      rw [hother_sum, hrest]
      ring
    have hzero := hj₃ K_idx hj₃K c (g a_r) hcK hrel
    intro a
    by_cases ha : a = a_r
    · subst ha; exact hzero.2
    · have hca := hzero.1 (eK a).1
      simpa [c, (eK a).2, ha] using hca
  -- Step 3: Extract `k`-element row bases `S₁ ⊆ P 0` and `S₂ ⊆ P 2`
  rcases exists_invertible_row_subset (fun i a => rowVec (e0 i).1 (eB a)) hcol0 with
    ⟨I₁, eI₁, hdet₁⟩
  rcases exists_invertible_row_subset (fun i a => rowVec (e2 i).1 (eB a)) hcol2 with
    ⟨I₂, eI₂, hdet₂⟩
  let S₁ : Finset V := I₁.image (fun i => (e0 i).1)
  let S₂ : Finset V := I₂.image (fun i => (e2 i).1)
  have hS₁card : S₁.card = k := by
    have hI₁ : I₁.card = k := by simpa using (Fintype.card_congr eI₁).symm
    rw [Finset.card_image_of_injective _ (fun a b h => e0.injective (Subtype.ext h)), hI₁]
  have hS₂card : S₂.card = k := by
    have hI₂ : I₂.card = k := by simpa using (Fintype.card_congr eI₂).symm
    rw [Finset.card_image_of_injective _ (fun a b h => e2.injective (Subtype.ext h)), hI₂]
  have hS₁sub : S₁ ⊆ P 0 := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (e0 i).2
  have hS₂sub : S₂ ⊆ P 2 := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (e2 i).2
  refine ⟨B₀, S₁, S₂, r, hB₀card, hS₁card, hS₂card,
    (hdisj 1 0 (by decide)).mono hB₀sub hS₁sub,
    (hdisj 1 2 (by decide)).mono hB₀sub hS₂sub,
    (hdisj 0 2 (by decide)).mono hS₁sub hS₂sub, ?_, ?_⟩
  · let eS₁ : Fin k ≃ S₁ :=
      { toFun := fun a => ⟨(e0 (eI₁ a).1).1, Finset.mem_image_of_mem _ (eI₁ a).2⟩
        invFun := fun s =>
          have h : ∃ i ∈ I₁, (e0 i).1 = s.1 := Finset.mem_image.mp s.2
          eI₁.symm ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        left_inv := fun a => by
          dsimp only
          have h : ∃ i ∈ I₁, (e0 i).1 = (e0 (eI₁ a).1).1 := ⟨(eI₁ a).1, (eI₁ a).2, rfl⟩
          have hspec := Classical.choose_spec h
          have heq : Classical.choose h = (eI₁ a).1 := e0.injective (Subtype.ext hspec.2)
          have : (⟨Classical.choose h, hspec.1⟩ : I₁) = eI₁ a := Subtype.ext heq
          rw [this, Equiv.symm_apply_apply]
        right_inv := fun s => by
          dsimp only; apply Subtype.ext
          have h : ∃ i ∈ I₁, (e0 i).1 = s.1 := Finset.mem_image.mp s.2
          have hspec := Classical.choose_spec h
          rw [Equiv.apply_symm_apply]; exact hspec.2 }
    exact ⟨eS₁, eB, hdet₁⟩
  · let eS₂ : Fin k ≃ S₂ :=
      { toFun := fun a => ⟨(e2 (eI₂ a).1).1, Finset.mem_image_of_mem _ (eI₂ a).2⟩
        invFun := fun s =>
          have h : ∃ i ∈ I₂, (e2 i).1 = s.1 := Finset.mem_image.mp s.2
          eI₂.symm ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        left_inv := fun a => by
          dsimp only
          have h : ∃ i ∈ I₂, (e2 i).1 = (e2 (eI₂ a).1).1 := ⟨(eI₂ a).1, (eI₂ a).2, rfl⟩
          have hspec := Classical.choose_spec h
          have heq : Classical.choose h = (eI₂ a).1 := e2.injective (Subtype.ext hspec.2)
          have : (⟨Classical.choose h, hspec.1⟩ : I₂) = eI₂ a := Subtype.ext heq
          rw [this, Equiv.symm_apply_apply]
        right_inv := fun s => by
          dsimp only; apply Subtype.ext
          have h : ∃ i ∈ I₂, (e2 i).1 = s.1 := Finset.mem_image.mp s.2
          have hspec := Classical.choose_spec h
          rw [Equiv.apply_symm_apply]; exact hspec.2 }
    exact ⟨eS₂, eB, hdet₂⟩

end Harborth.Paper2
