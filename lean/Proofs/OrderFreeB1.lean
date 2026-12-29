import OrderFreeCycle
/-! Corollary 9(b) stated directly with the four B1 identities,
the actual crossing table, and the chosen three-edge base paths. -/
namespace Harborth.OrderFree
open Finset Module
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {N M n : ℕ}

structure B1 (D : Bip.Drawing N M) (R : Arr K N M) : Prop where
  diag : ∀ e, R e e = 1
  incident : ∀ i j p q, i = j ∧ p ≠ q ∨ i ≠ j ∧ p = q → R (i,p) (j,q) + R (j,q) (i,p) = 1
  disjoint : ∀ i j p q, i ≠ j → p ≠ q →
    R (i,p) (j,q) = if Bip.meet D (i,p) (j,q) then 1 else 0
  cycles : ∀ x y : Grid N M → K, cycle x → cycle y → ∑ e, ∑ f, x e * y f * R e f = 0

theorem ribbon_B1 [CharP K 2] (A : Axis N) (P : Axis M) (D : Bip.Drawing N M)
    (hd : ∀ e f, Bip.meet D e f ↔ Cross A P e f) : B1 D (ribbon A P K) := by
  refine ⟨fun e => diagonal A P e.1 e.2,incident_sum A P,?_,fun _ _ => axis_cycle A P⟩
  intro i j p q hi hp
  rw [independent A P i j p q hi hp]
  simp only [hd]

def TierZero (A : Axis N) (P : Axis M) (D : Bip.Drawing N M) (R : Arr K N M)
    (u : Fin N → K) (s : Fin M → K) (c : Coeff K n) : Prop :=
  (∀ e f, Bip.meet D e f → eval u s c e f = 0) ∧
    ∀ (r w : Fin n) (a b : Fin (n+1)), pair (weight u s (eval u s c)
      (fun i => u i ^ r.val) (fun p => s p ^ a.val)
      (fun j => u j ^ w.val) (fun q => s q ^ b.val)) (basePaths A P R) = 0

theorem tier_iff [CharP K 2] (A : Axis N) (P : Axis M) (D : Bip.Drawing N M)
    (hd : ∀ e f, Bip.meet D e f ↔ Cross A P e f) (ca : corner A) (cp : corner P)
    (u : Fin N → K) (s : Fin M → K) (c : Coeff K n) :
    TierZero A P D (ribbon A P K) u s c ↔ c ∈ system A P u s n (n+1) := by
  simp only [TierZero,hd,path_key A P ca cp]
  rfl

def B1Failure (n : ℕ) (hn : 33 ≤ n) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Algebra (ZMod 2) K)
    (w : Fin (2*n) ⊕ Fin (2*n+1) → K) (D : Bip.Drawing (2*n) (2*n+1))
    (R : Arr K (2*n) (2*n+1)) (S : Submodule K (Coeff K n)),
    AlgebraicIndependent (ZMod 2) w ∧ B1 D R ∧
    (∀ c, c ∈ S ↔ TierZero (columns hn) (rows n) D R (w ∘ Sum.inl) (w ∘ Sum.inr) c) ∧
    1837 ≤ finrank K S ∧ ∃ c ∈ S, c ≠ 0

theorem b1_counterexample (hn : 33 ≤ n) : B1Failure n hn := by
  obtain ⟨⟨D,hd⟩,K,field,ch,alg,w,hw,dim,c,hc,h⟩ := counterexample hn
  have ca : corner (columns hn) := ⟨mem_Iic.mpr le_rfl,fun _ h => mem_Iic.mp h⟩
  have cp : corner (rows n) := ⟨mem_Iic.mpr le_rfl,fun _ h => mem_Iic.mp h⟩
  exact ⟨K,field,ch,alg,w,D,_,_,hw,ribbon_B1 _ _ D hd,
    fun c => (tier_iff _ _ D hd ca cp _ _ c).symm,dim,c,h,hc⟩

theorem b1_counterexample_67_66 : B1Failure 33 (by decide) := b1_counterexample (by decide)

#print axioms b1_counterexample_67_66
#print axioms b1_counterexample
end
end Harborth.OrderFree
