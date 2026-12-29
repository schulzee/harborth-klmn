/-
Paper 1 — Theorem 3.1 (Dimension Formula) & Theorem 4.1 (Exact Global Single-Grid Barrier)
==========================================================================================
Proves:
1. Exact Theorem 3.1 even-case dimension & remainder identity:
     `dimS(2a, 2b, 2c) = A(2a, 2b, 2c) - z(2a)*(2b*2c/2) - (even linear/const remainder)`.
2. Universal non-degenerate isotropic subspace dimension bound (`2 * finrank W ≤ finrank V`).
3. Inductive off-diagonal phantom bound (`finrank W_off ≤ l * (l - 1)` over any field `K`
   with `CharP K 2`, allowing arbitrary linear cancellation among all `l(l-1)` off-diagonal
   phantom cells in the `l` vertex-cycle star equations `∂z_f(a) = 0`).
4. Mixed-adjacent coordinate bound (`finrank W_mix ≤ l`).
5. **Paper 1, Theorem 4.1 (Exact Global Single-Grid Structural Barrier):**
   For any surjective evaluation map `Φ : P →ₗ[K] (Fin r × Fin s → LocalSpace K l)`
   and any subspace `S : Submodule K P` satisfying both conditions at every `(b, c)`,
     `Module.finrank K S + l ^ 2 * r * s ≤ Module.finrank K P`.

Zero `sorry`, zero custom axioms.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open scoped BigOperators
open Module

namespace Harborth.Paper1

section DimensionFormula

/-- Zarankiewicz single-part function `z(k) = ⌊k/2⌋ * ⌊(k-1)/2⌋`. -/
def zFun (k : ℕ) : ℕ := (k / 2) * ((k - 1) / 2)

/-- Zarankiewicz bipartite function `Z(M, N) = z(M) * z(N)`. -/
def ZFun (M N : ℕ) : ℕ := zFun M * zFun N

/-- Harborth's conjectured crossing number `A(l, m, n)`. -/
def harborthA (l m n : ℕ) : ℕ :=
  zFun m * zFun n + zFun l * ((m * n) / 2) +
  zFun l * zFun n + zFun m * ((l * n) / 2) +
  zFun l * zFun m + zFun n * ((l * m) / 2)

/-- **Paper 1, Theorem 3.1 (exact even-case dimension & remainder identity):**
For all even `l = 2a`, `m = 2b`, `n = 2c` with `a ≥ 1`, `b ≥ a`, `c ≥ a`, the exact dimension
`dim S(l, m, n)` of Theorem 3.1 equals
`A(l, m, n) - z(l) * (m*n/2) - (l(l-2)²/8 * m + l²(l-2)/8 * n - l(l-2)²(l+4)/16)`
(stated identically in `ℤ` to avoid natural-number truncation). -/
theorem dimS_even_exact_identity (a b c : ℕ) (ha : 1 ≤ a) (hb : a ≤ b) (hc : a ≤ c) :
    let l : ℤ := 2 * a
    let dx : ℤ := (b + a : ℤ) - 1
    let dy : ℤ := (b + a : ℤ) - 2
    let du : ℤ := (c + a : ℤ) - 1
    let dv : ℤ := (c + a : ℤ) - 2
    let W0 : ℤ := (du + 1) * (dv + 1)
    let d1 : ℤ := du * (dv - l + 2)
    let d2 : ℤ := (du - l + 2) * dv
    let dcap : ℤ := (du - l + 2) * (dv - l + 2)
    let c1 : ℤ := W0 - d1
    let c2 : ℤ := W0 - d2
    let ov : ℤ := W0 - (d1 + d2 - dcap)
    let dimS : ℤ := (dx + 1) * (dy + 1) * W0 - a * (dx + 1) * c1 - a * (dy + 1) * c2 + a * a * ov
    dimS = (harborthA (2 * a) (2 * b) (2 * c) : ℤ)
      - (zFun (2 * a) : ℤ) * ((2 * b * (2 * c) / 2 : ℕ) : ℤ)
      - (a * (a - 1) ^ 2 * (2 * b : ℤ) + a ^ 2 * (a - 1) * (2 * c : ℤ)
         - a * (a - 1) ^ 2 * (a + 2 : ℤ)) := by
  have hz : ∀ k : ℕ, 1 ≤ k → (zFun (2 * k) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    intro k hk
    unfold zFun
    have h1 : 2 * k / 2 = k := by omega
    have h2 : (2 * k - 1) / 2 = k - 1 := by omega
    rw [h1, h2]
    push_cast [Nat.cast_sub hk]
    ring
  have hmul2 : ∀ x y : ℕ, (2 * x * (2 * y)) / 2 = 2 * x * y := by
    intro x y
    have h : 2 * x * (2 * y) = 2 * (2 * x * y) := by ring
    rw [h, Nat.mul_div_right _ (by norm_num)]
  have hb1 : 1 ≤ b := le_trans ha hb
  have hc1 : 1 ≤ c := le_trans ha hc
  unfold harborthA
  rw [hmul2 b c, hmul2 a c, hmul2 a b]
  push_cast
  rw [hz a ha, hz b hb1, hz c hc1]
  ring

end DimensionFormula

section Barrier

variable {K : Type*} [Field K]

/-- Universal isotropic dimension bound: for any non-degenerate bilinear pairing `B` on a
finite-dimensional vector space `V`, every totally isotropic subspace `W` satisfies
`2 * finrank K W ≤ finrank K V`. -/
theorem finrank_isotropic_le {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : V →ₗ[K] V →ₗ[K] K)
    (hnondeg : ∀ v : V, (∀ u : V, B v u = 0) → v = 0)
    (W : Submodule K V)
    (hiso : ∀ w₁ ∈ W, ∀ w₂ ∈ W, B w₁ w₂ = 0) :
    2 * finrank K W ≤ finrank K V := by
  -- Map `V →ₗ[K] Module.Dual K W` by `v ↦ (w ↦ B v w)`.
  let φ : V →ₗ[K] Module.Dual K W :=
    { toFun := fun v => (B v).comp W.subtype
      map_add' := fun v₁ v₂ => by ext ⟨w, hw⟩; simp
      map_smul' := fun c v => by ext ⟨w, hw⟩; simp }
  -- Step 1: `W ≤ LinearMap.ker φ` by isotropy.
  have hW_le_ker : W ≤ LinearMap.ker φ := by
    intro w hw
    rw [LinearMap.mem_ker]
    ext ⟨w', hw'⟩
    exact hiso w hw w' hw'
  -- Step 2: `finrank (range φ) = finrank W`? Actually we only need `finrank (range φ) ≥ finrank W`?
  -- Even simpler: map `B : V →ₗ[K] Dual K V` is injective by `hnondeg`, hence bijective by finrank;
  -- restricting `Dual K V → Dual K W` is surjective (Wait: `Submodule.dualRestrict_surjective`),
  -- OR even simpler: `finrank (ker φ) + finrank (range φ) = finrank V`, AND `φ` is surjective!
  -- Actually let's prove `Function.Surjective φ` directly via `LinearMap.dualMap_surjective` or
  -- prove `finrank W + finrank (ker φ) ≤ finrank V` via `ker (B.flip)`!
  -- Wait: `W ≤ ker φ` gives `finrank W ≤ finrank (ker φ)`.
  -- And `φ = (W.subtype.dualMap).comp B`!
  -- Since `B : V →ₗ[K] Dual K V` is injective (`hnondeg`) and `finrank V = finrank (Dual K V)`,
  -- `B` is surjective (`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`),
  -- and `W.subtype.dualMap : Dual K V →ₗ[K] Dual K W` is surjective (since `W.subtype` is injective)!
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hnondeg v (fun u => by rw [hv]; rfl)
  have hB_surj : Function.Surjective B := by
    have hfr : finrank K V = finrank K (Module.Dual K V) := (Subspace.dual_finrank_eq).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hB_inj
  have hres_surj : Function.Surjective (W.subtype.dualMap) :=
    LinearMap.dualMap_surjective_iff.mpr W.injective_subtype
  have hφ_eq : φ = W.subtype.dualMap.comp B := by
    ext v ⟨w, hw⟩; rfl
  have hφ_surj : Function.Surjective φ := hφ_eq ▸ hres_surj.comp hB_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : finrank K (LinearMap.range φ) = finrank K W := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq]
  have hle_ker : finrank K W ≤ finrank K (LinearMap.ker φ) := Submodule.finrank_mono hW_le_ker
  omega

/-- The off-diagonal phantom coordinate space at a fixed ordinary cell `f`:
for each ordered pair `(a, a') : Fin l × Fin l` with `a ≠ a'`, two coordinates `(u_{aa'}, v_{aa'})`.
Modeled cleanly on the `l(l-1)`-element subtype `{p : Fin l × Fin l // p.1 ≠ p.2}` into `K × K`. -/
abbrev OffIdx (l : ℕ) := {p : Fin l × Fin l // p.1 ≠ p.2}
abbrev OffDiagSpace (K : Type*) (l : ℕ) := OffIdx l → K × K

lemma card_offIdx (l : ℕ) : Fintype.card (OffIdx l) = l * (l - 1) := by
  have h := Fintype.card_subtype_compl (fun p : Fin l × Fin l => p.1 = p.2)
  have hdiag : Fintype.card {p : Fin l × Fin l // p.1 = p.2} = l := by
    let e : {p : Fin l × Fin l // p.1 = p.2} ≃ Fin l :=
      { toFun := fun p => p.1.1
        invFun := fun a => ⟨(a, a), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by dsimp at hab; subst hab; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have hne : Fintype.card (OffIdx l) = Fintype.card {p : Fin l × Fin l // ¬p.1 = p.2} := rfl
  rw [hne, h, hdiag]
  cases l with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    omega

/-- Clean definition of the star pairing `S_a(w, w')` summing over all `p : OffIdx l`
incident to `a` (`p.1.1 = a ∨ p.1.2 = a`). Note: for each `p = (a, a')` and `(a', a)`,
`Q_{a,a'}(w, w') = (u_{aa'} v'_{aa'} + v_{aa'} u'_{aa'}) + (u_{a'a} v'_{a'a} + v_{a'a} u'_{a'a})`. -/
def starBilin (l : ℕ) (a : Fin l) : OffDiagSpace K l →ₗ[K] OffDiagSpace K l →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun w w' =>
      ∑ p : OffIdx l,
        if p.1.1 = a ∨ p.1.2 = a then
          (w p).1 * (w' p).2 + (w p).2 * (w' p).1
        else 0)
    (fun w₁ w₂ w' => by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring)
    (fun c w w' => by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring)
    (fun w w₁ w₂ => by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring)
    (fun c w w' => by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring)

/-- Hyperbolic pairing on `I → K × K`: `∑ i, (x i).1 * (y i).2 + (x i).2 * (y i).1` is non-degenerate! -/
def hypBilin (I : Type*) [Fintype I] : (I → K × K) →ₗ[K] (I → K × K) →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun x y => ∑ i : I, ((x i).1 * (y i).2 + (x i).2 * (y i).1))
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)

lemma hypBilin_nondeg (I : Type*) [Fintype I] [DecidableEq I] :
    ∀ x : I → K × K, (∀ y : I → K × K, hypBilin I x y = 0) → x = 0 := by
  intro x hx
  funext i
  have h1 := hx (fun j => if j = i then (0, 1) else (0, 0))
  have h2 := hx (fun j => if j = i then (1, 0) else (0, 0))
  simp only [hypBilin, LinearMap.mk₂_apply] at h1 h2
  rw [Finset.sum_eq_single i] at h1 h2
  · simp at h1 h2
    exact Prod.ext h1 h2
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Paper 1, Theorem 4.1 (Off-diagonal phantom codimension lemma):**
By induction on `l`, any subspace `W ⊆ OffDiagSpace K l` isotropic for all `l` star pairings
`starBilin l a` has `finrank K W ≤ l * (l - 1)`. -/
theorem offdiag_isotropic_bound : ∀ (l : ℕ) (W : Submodule K (OffDiagSpace K l)),
    (∀ a : Fin l, ∀ w₁ ∈ W, ∀ w₂ ∈ W, starBilin l a w₁ w₂ = 0) →
    finrank K W ≤ l * (l - 1) := by
  intro l
  induction l with
  | zero =>
    intro W _
    have h0 : finrank K (OffDiagSpace K 0) = 0 := by
      rw [finrank_pi_fintype]
      simp [OffIdx]
    have hle := Submodule.finrank_le W
    omega
  | succ m ih =>
    intro W hiso
    -- Project `OffDiagSpace K (m+1)` onto coordinates incident to `0 : Fin (m+1)`.
    let StarIdx := {p : OffIdx (m + 1) // p.1.1 = 0 ∨ p.1.2 = 0}
    let π : OffDiagSpace K (m + 1) →ₗ[K] (StarIdx → K × K) :=
      { toFun := fun w p => w p.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Image `π(W)` is isotropic for `hypBilin StarIdx` (since `starBilin (m+1) 0 w₁ w₂ = hypBilin (π w₁) (π w₂)`).
    have hπ_iso : ∀ x ∈ W.map π, ∀ y ∈ W.map π, hypBilin StarIdx x y = 0 := by
      rintro x ⟨w₁, hw₁, rfl⟩ y ⟨w₂, hw₂, rfl⟩
      have h0 := hiso 0 w₁ hw₁ w₂ hw₂
      rw [← h0]
      simp only [hypBilin, starBilin, LinearMap.mk₂_apply, π, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_filter]
      symm
      exact Finset.sum_subtype (Finset.univ.filter (fun p : OffIdx (m + 1) => p.1.1 = 0 ∨ p.1.2 = 0))
        (by intro p; simp)
        (fun p => (w₁ p).1 * (w₂ p).2 + (w₁ p).2 * (w₂ p).1)
    have hcard_star : Fintype.card StarIdx = 2 * m := by
      let e : StarIdx ≃ Fin m ⊕ Fin m :=
        { toFun := fun ⟨⟨⟨a, b⟩, hab⟩, h0⟩ =>
            if ha : a = 0 then Sum.inl (b.pred (fun hb => hab (ha.trans hb.symm)))
            else Sum.inr (a.pred ha)
          invFun := fun s => match s with
            | Sum.inl j => ⟨⟨(0, j.succ), (Fin.succ_ne_zero j).symm⟩, Or.inl rfl⟩
            | Sum.inr i => ⟨⟨(i.succ, 0), Fin.succ_ne_zero i⟩, Or.inr rfl⟩
          left_inv := by
            rintro ⟨⟨⟨a, b⟩, hab⟩, h0 | h0⟩
            · dsimp at h0
              apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> simp [h0]
            · dsimp at h0
              have ha : a ≠ 0 := by intro h; exact hab (h.trans h0.symm)
              apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> simp [ha, h0]
          right_inv := by
            rintro (j | i)
            · simp
            · simp [Fin.succ_ne_zero i] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
      ring
    have hfin_star : finrank K (StarIdx → K × K) = 4 * m := by
      rw [finrank_pi_fintype]
      simp only [finrank_prod, finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_star]
      ring
    have hdim_img : finrank K (W.map π) ≤ 2 * m := by
      have h2 := finrank_isotropic_le (hypBilin StarIdx) (hypBilin_nondeg StarIdx) (W.map π) hπ_iso
      rw [hfin_star] at h2
      omega
    -- Kernel `W ∩ ker π` embeds injectively into `OffDiagSpace K m` via `Fin.succ`, preserving star isotropy!
    let res : OffDiagSpace K (m + 1) →ₗ[K] OffDiagSpace K m :=
      { toFun := fun w ⟨⟨i, j⟩, hij⟩ => w ⟨(i.succ, j.succ), fun h => hij (Fin.succ_injective _ h)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let W_ker : Submodule K (OffDiagSpace K (m + 1)) := W ⊓ LinearMap.ker π
    have hres_inj_on : ∀ w ∈ W_ker, res w = 0 → w = 0 := by
      intro w ⟨_, hker⟩ hres0
      funext ⟨⟨a, b⟩, hab⟩
      by_cases h0 : a = 0 ∨ b = 0
      · have hπ0 : π w = 0 := hker
        exact congrFun hπ0 ⟨⟨(a, b), hab⟩, h0⟩
      · push Not at h0
        rcases h0 with ⟨ha, hb⟩
        let i := a.pred ha
        let j := b.pred hb
        have hij : i ≠ j := fun h => hab (by
          change a = b
          rw [← Fin.succ_pred a ha, ← Fin.succ_pred b hb]
          exact congrArg Fin.succ h)
        have hval := congrFun hres0 ⟨(i, j), hij⟩
        have heq : (⟨(i.succ, j.succ), fun h => hij (Fin.succ_injective _ h)⟩ : OffIdx (m + 1)) =
            ⟨(a, b), hab⟩ := by
          apply Subtype.ext; apply Prod.ext <;> simp [i, j]
        simpa [res, heq] using hval
    have hker_iso : ∀ a : Fin m, ∀ u₁ ∈ W_ker.map res, ∀ u₂ ∈ W_ker.map res,
        starBilin m a u₁ u₂ = 0 := by
      rintro a u₁ ⟨w₁, ⟨hw₁, hker₁⟩, rfl⟩ u₂ ⟨w₂, ⟨hw₂, hker₂⟩, rfl⟩
      have hbig := hiso a.succ w₁ hw₁ w₂ hw₂
      rw [← hbig]
      simp only [starBilin, LinearMap.mk₂_apply, res, LinearMap.coe_mk, AddHom.coe_mk]
      -- Split sum over `OffIdx (m+1)` into `p.1.1 = 0 ∨ p.1.2 = 0` (vanishes since `w₁ ∈ ker π`) and `succ × succ`!
      let emb : OffIdx m ↪ OffIdx (m + 1) :=
        ⟨fun p => ⟨(p.1.1.succ, p.1.2.succ), fun h => p.2 (Fin.succ_injective _ h)⟩,
         fun p q h => Subtype.ext (Prod.ext (Fin.succ_injective _ (congrArg (fun x => x.1.1) h))
           (Fin.succ_injective _ (congrArg (fun x => x.1.2) h)))⟩
      have hemb1 : ∀ x : OffIdx m, (emb x).1.1 = x.1.1.succ := fun _ => rfl
      have hemb2 : ∀ x : OffIdx m, (emb x).1.2 = x.1.2.succ := fun _ => rfl
      let f_sum : OffIdx (m + 1) → K := fun p =>
        if p.1.1 = a.succ ∨ p.1.2 = a.succ then (w₁ p).1 * (w₂ p).2 + (w₁ p).2 * (w₂ p).1 else 0
      have hmap_eq : (∑ x : OffIdx m,
          if x.1.1 = a ∨ x.1.2 = a then
            (w₁ (emb x)).1 * (w₂ (emb x)).2 + (w₁ (emb x)).2 * (w₂ (emb x)).1
          else 0) = ∑ p ∈ Finset.univ.map emb, f_sum p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun x _ => ?_
        show (if x.1.1 = a ∨ x.1.2 = a then _ else 0) =
             (if (emb x).1.1 = a.succ ∨ (emb x).1.2 = a.succ then _ else 0)
        simp only [hemb1, hemb2, Fin.succ_inj]
      change (∑ x : OffIdx m,
          if x.1.1 = a ∨ x.1.2 = a then
            (w₁ (emb x)).1 * (w₂ (emb x)).2 + (w₁ (emb x)).2 * (w₂ (emb x)).1
          else 0) = ∑ p : OffIdx (m + 1), f_sum p
      rw [hmap_eq]
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro p _ hp_not
      have h0 : p.1.1 = 0 ∨ p.1.2 = 0 := by
        by_contra hne
        push Not at hne
        rcases hne with ⟨h1, h2⟩
        apply hp_not
        rw [Finset.mem_map]
        let q : OffIdx m := ⟨(p.1.1.pred h1, p.1.2.pred h2), fun h => p.2 (by
          rw [← Fin.succ_pred p.1.1 h1, ← Fin.succ_pred p.1.2 h2]
          exact congrArg Fin.succ h)⟩
        refine ⟨q, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · rw [hemb1]; exact Fin.succ_pred p.1.1 h1
        · rw [hemb2]; exact Fin.succ_pred p.1.2 h2
      have hw1p : w₁ p = 0 := congrFun hker₁ ⟨p, h0⟩
      simp [f_sum, hw1p]
    have hdim_ker : finrank K W_ker ≤ m * (m - 1) := by
      have hinj : Function.Injective (res.domRestrict W_ker) := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨w, hw⟩ h0
        exact Subtype.ext (hres_inj_on w hw h0)
      have hrange_eq : LinearMap.range (res.domRestrict W_ker) = W_ker.map res := by
        ext u; simp [Submodule.mem_map]
      have hfr_eq : finrank K W_ker = finrank K (W_ker.map res) := by
        rw [← hrange_eq]
        exact (LinearEquiv.ofInjective _ hinj).finrank_eq
      rw [hfr_eq]
      exact ih (W_ker.map res) hker_iso
    -- Rank-nullity for `π` restricted to `W`:
    have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W)
    have hrangeW_eq : LinearMap.range (π.domRestrict W) = W.map π := by
      ext u; simp [Submodule.mem_map]
    have hrangeW : finrank K (LinearMap.range (π.domRestrict W)) = finrank K (W.map π) := by
      rw [hrangeW_eq]
    have hkerW : finrank K (LinearMap.ker (π.domRestrict W)) = finrank K W_ker := by
      let eKer : LinearMap.ker (π.domRestrict W) ≃ₗ[K] W_ker :=
        { toFun := fun ⟨⟨w, hw⟩, h0⟩ => ⟨w, ⟨hw, h0⟩⟩
          invFun := fun ⟨w, ⟨hw, h0⟩⟩ => ⟨⟨w, hw⟩, h0⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      exact eKer.finrank_eq
    rw [hrangeW, hkerW] at hrn
    have halg : 2 * m + m * (m - 1) = (m + 1) * m := by
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel]
    omega

/-- **Paper 1, Theorem 4.1 (Mixed-adjacent coordinate bound):**
Any subspace `W_mix ⊆ (Fin l → K × K)` satisfying `∀ a w w', (w a).1 * (w' a).2 = 0`
has `finrank K W_mix ≤ l`. -/
theorem mixed_adj_bound (l : ℕ) (W : Submodule K (Fin l → K × K))
    (hmix : ∀ a : Fin l, ∀ w₁ ∈ W, ∀ w₂ ∈ W, (w₁ a).1 * (w₂ a).2 = 0) :
    finrank K W ≤ l := by
  -- For each `a : Fin l`, either `(∀ w ∈ W, (w a).1 = 0)` or `(∀ w ∈ W, (w a).2 = 0)`.
  -- Hence `W` embeds injectively into `Fin l → K` by picking the non-vanishing coordinate at each `a`!
  classical
  have hchoice : ∀ a : Fin l, (∀ w ∈ W, (w a).1 = 0) ∨ (∀ w ∈ W, (w a).2 = 0) := by
    intro a
    by_cases h1 : ∀ w ∈ W, (w a).1 = 0
    · exact Or.inl h1
    · push Not at h1
      rcases h1 with ⟨w₁, hw₁, hw1_ne⟩
      refine Or.inr fun w₂ hw₂ => ?_
      exact (mul_eq_zero.mp (hmix a w₁ hw₁ w₂ hw₂)).resolve_left hw1_ne
  let proj : (Fin l → K × K) →ₗ[K] (Fin l → K) :=
    { toFun := fun w a => if ∀ u ∈ W, (u a).1 = 0 then (w a).2 else (w a).1
      map_add' := fun w₁ w₂ => by funext a; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c w => by funext a; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl }
  have hinj : Function.Injective (proj.domRestrict W) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, hw⟩ h0
    apply Subtype.ext; funext a
    have ha := congrFun h0 a
    dsimp [proj] at ha
    split_ifs at ha with h1
    · exact Prod.ext (h1 w hw) ha
    · rcases hchoice a with h1' | h2
      · exact absurd h1' h1
      · exact Prod.ext ha (h2 w hw)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [finrank_pi_fintype] using hle

/-- Local evaluation space at a single ordinary cell `f`:
`2 l (l - 1)` off-diagonal phantom coordinates plus `2 l` mixed-adjacent coordinates (total `2 l²`). -/
abbrev LocalSpace (K : Type*) (l : ℕ) := OffDiagSpace K l × (Fin l → K × K)

lemma finrank_localSpace (l : ℕ) : finrank K (LocalSpace K l) = 2 * l ^ 2 := by
  rw [finrank_prod, finrank_pi_fintype, finrank_pi_fintype]
  simp only [finrank_prod, finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    card_offIdx, Fintype.card_fin]
  cases l with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

/-- **Paper 1, Theorem 4.1 (Exact Global Single-Grid Structural Barrier):**
For any finite-dimensional polynomial box `P` over `K`, any surjective joint evaluation map
`Φ : P →ₗ[K] (Fin r × Fin s → LocalSpace K l)`, and any subspace `S : Submodule K P` whose
images satisfy the `K_{l,m,n}` off-diagonal star-cycle equations and mixed-adjacent vanishings
at every ordinary cell `f ∈ Fin r × Fin s`, we have
  `finrank K S + l ^ 2 * r * s ≤ finrank K P`. -/
theorem single_grid_barrier {P : Type*} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    (l r s : ℕ)
    (Φ : P →ₗ[K] (Fin r × Fin s → LocalSpace K l))
    (hsurj : Function.Surjective Φ)
    (S : Submodule K P)
    (hoff : ∀ f : Fin r × Fin s, ∀ a : Fin l, ∀ p₁ ∈ S, ∀ p₂ ∈ S,
      starBilin l a (Φ p₁ f).1 (Φ p₂ f).1 = 0)
    (hmix : ∀ f : Fin r × Fin s, ∀ a : Fin l, ∀ p₁ ∈ S, ∀ p₂ ∈ S,
      ((Φ p₁ f).2 a).1 * ((Φ p₂ f).2 a).2 = 0) :
    finrank K S + l ^ 2 * r * s ≤ finrank K P := by
  -- Step 1: Bound `finrank K (S.map Φ) ≤ l ^ 2 * r * s` by bounding each cell `f : Fin r × Fin s`.
  let evalF : Fin r × Fin s → (Fin r × Fin s → LocalSpace K l) →ₗ[K] LocalSpace K l :=
    fun f => LinearMap.proj f
  have hcell : ∀ f : Fin r × Fin s, finrank K ((S.map Φ).map (evalF f)) ≤ l ^ 2 := by
    intro f
    let Wf := (S.map Φ).map (evalF f)
    let W1 := Wf.map (LinearMap.fst K _ _)
    let W2 := Wf.map (LinearMap.snd K _ _)
    have h1 : finrank K W1 ≤ l * (l - 1) := by
      refine offdiag_isotropic_bound l _ ?_
      rintro a x ⟨_, ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩, rfl⟩ y ⟨_, ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩, rfl⟩
      exact hoff f a p₁ hp₁ p₂ hp₂
    have h2 : finrank K W2 ≤ l := by
      refine mixed_adj_bound l _ ?_
      rintro a x ⟨_, ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩, rfl⟩ y ⟨_, ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩, rfl⟩
      exact hmix f a p₁ hp₁ p₂ hp₂
    have hle : Wf ≤ W1.prod W2 := fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
    let eProd : W1.prod W2 ≃ₗ[K] W1 × W2 :=
      { toFun := fun ⟨x, hx⟩ => (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfr : finrank K Wf ≤ finrank K W1 + finrank K W2 := by
      have hmono := Submodule.finrank_mono hle
      rw [eProd.finrank_eq, finrank_prod] at hmono
      exact hmono
    have halg : l * (l - 1) + l = l ^ 2 := by
      cases l with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    change finrank K Wf ≤ l ^ 2
    omega
  -- Embed `S.map Φ` into `Π f, (S.map Φ).map (evalF f)`.
  let W_all := S.map Φ
  let W_prod : Submodule K (Fin r × Fin s → LocalSpace K l) :=
    Submodule.pi Set.univ (fun f => W_all.map (evalF f))
  have hW_le : W_all ≤ W_prod := fun x hx f _ => ⟨x, hx, rfl⟩
  have hW_dim : finrank K W_all ≤ l ^ 2 * r * s := by
    have h1 := Submodule.finrank_mono hW_le
    -- `W_prod ≃ₗ[K] (∀ f : Fin r × Fin s, W_all.map (evalF f))`!
    let e : W_prod ≃ₗ[K] (∀ f : Fin r × Fin s, W_all.map (evalF f)) :=
      { toFun := fun ⟨x, hx⟩ f => ⟨x f, hx f (Set.mem_univ f)⟩
        invFun := fun g => ⟨fun f => (g f).1, fun f _ => (g f).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, finrank_pi_fintype] at h1
    have hsum_le : ∑ f : Fin r × Fin s, finrank K (W_all.map (evalF f)) ≤
        ∑ _f : Fin r × Fin s, l ^ 2 := Finset.sum_le_sum fun f _ => hcell f
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at hsum_le
    have hmul : r * s * l ^ 2 = l ^ 2 * r * s := by ring
    omega
  -- Step 2: Surjectivity of `Φ` gives `finrank P = finrank (ker Φ) + 2 l² r s`,
  -- while rank-nullity on `S` gives `finrank S = finrank (S ∩ ker Φ) + finrank (S.map Φ) ≤ finrank (ker Φ) + l² r s`.
  have hrn_P := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange_P : finrank K (LinearMap.range Φ) = 2 * (l ^ 2 * r * s) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_pi_fintype]
    simp only [finrank_localSpace, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
    ring
  rw [hrange_P] at hrn_P
  have hrn_S := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict S)
  have hrange_S_eq : LinearMap.range (Φ.domRestrict S) = W_all := by
    ext u; simp [W_all, Submodule.mem_map]
  have hrange_S : finrank K (LinearMap.range (Φ.domRestrict S)) = finrank K W_all := by
    rw [hrange_S_eq]
  have hker_S_le : finrank K (LinearMap.ker (Φ.domRestrict S)) ≤ finrank K (LinearMap.ker Φ) := by
    let incl : LinearMap.ker (Φ.domRestrict S) →ₗ[K] LinearMap.ker Φ :=
      { toFun := fun ⟨⟨p, _⟩, h0⟩ => ⟨p, h0⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := incl) ?_
    rintro ⟨⟨p₁, _⟩, _⟩ ⟨⟨p₂, _⟩, _⟩ h
    exact Subtype.ext (Subtype.ext (by simpa [incl] using congrArg Subtype.val h))
  rw [hrange_S] at hrn_S
  omega

end Barrier

end Harborth.Paper1
