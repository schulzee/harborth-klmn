import SplitAllMatrix
/-! Disjoint cluster rates give the strip test after edits on free cells. -/
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenScalar.Grid Harborth.SplitAll
open OrderOne.Shift Finset
noncomputable section
variable {K : Type} [Field K] {a b p α N M : ℕ} {D : Data K N M}
    {x : Fin M → K} {y : Fin N → K}

def Independent (x : Fin M → K) (y : Fin N → K) : Prop :=
  (∀ i, y i ≠ 0) ∧ ∀ S : Finset (Fin N), ∃ φ : K →+* Fr K,
    (∀ i, φ (x i) = base (x i)) ∧ ∀ i, φ (y i) = if i ∈ S then base (y i) * inc Polynomial.X else base (y i)

lemma row_indep (N M : ℕ) : Independent (cols N M) (rows N M) := by
  constructor
  · intro i
    exact (map_ne_zero_iff _ (IsFractionRing.injective
      (MvPolynomial (Fin (N+M)) (ZMod 2)) (Joint N M))).mpr (MvPolynomial.X_ne_zero _)
  intro S
  obtain ⟨φ,h,k⟩ := field_scale N M S ∅
  refine ⟨φ,fun i => by simp [k,base,inc],?_⟩
  intro i; by_cases e : i ∈ S <;> simp [h,e,base,inc]

lemma col_indep (N M : ℕ) : Independent (rows N M) (cols N M) := by
  constructor
  · intro i
    exact (map_ne_zero_iff _ (IsFractionRing.injective
      (MvPolynomial (Fin (N+M)) (ZMod 2)) (Joint N M))).mpr (MvPolynomial.X_ne_zero _)
  intro S
  obtain ⟨φ,h,k⟩ := field_scale N M ∅ S
  refine ⟨φ,fun i => by simp [h,base,inc],?_⟩
  intro i; by_cases e : i ∈ S <;> simp [k,e,base,inc]

lemma bracket_scale (ind : Independent x y) (S : Finset (Fin N))
    {T : Fin N → Fin M → Fin M → K} (bit : ∀ z i j, T z i j = 0 ∨ T z i j = 1) :
    Scale y (augmented (bracket (a:=a) (b:=b) x T)) S := by
  obtain ⟨φ,h,k⟩ := ind.2 S
  refine ⟨φ,?_,k⟩
  intro z v s
  cases s with
  | inl w =>
    have e (i j) : φ (T z i j) = base (T z i j) := by
      rcases bit z i j with t|t <;> simp [t]
    simp only [augmented,Sum.elim_inl,bracket,localTest,tested,lagrangeWeight,map_sum,
      map_prod,map_mul,map_pow,map_inv₀,map_sub,map_add,h,e]
  | inr w => simp only [augmented,Sum.elim_inr];split <;> simp

def Cover (x : Fin M → K) (y : Fin N → K) (T : Fin N → Fin M → Fin M → K)
    (a p b : ℕ) : Prop :=
  ∃ (s : ℕ) (S : Fin s → Finset (Fin N)) (r : Fin s → ℕ),
    Set.PairwiseDisjoint Set.univ S ∧ p+1 ≤ ∑ i, r i ∧
    ∀ i, Rate y (augmented (bracket (a:=a) (b:=b) x T)) (S i) (r i)

theorem cover_iff (ind : Independent x y) (hy : Function.Injective y)
    (bound : p+2 ≤ N) {T : Fin N → Fin M → Fin M → K}
    (bit : ∀ z i j, T z i j = 0 ∨ T z i j = 1) :
    Cover x y T a p b ↔ MomentRank y (bracket (a:=a) (b:=b) x T) p := by
  rw [← full_iff hy bound]
  constructor
  · rintro ⟨s,S,r,hdis,hq,hr⟩
    have all := disjoint_rates univ S r ind.1
      (fun i _ => bracket_scale (a:=a) (b:=b) ind (S i) bit)
      (by simpa using hdis) (fun i _ => hr i)
    exact all.mono (subset_univ _) hq
  intro h
  exact ⟨1,fun _ => univ,fun _ => p+1,by intro i _ j _ ne; exact (ne (Subsingleton.elim _ _)).elim,
    by simp,fun _ => h⟩

def FreeEdits (D : Data K N M) (r : Fin N) (a p b α : ℕ) (T : Fin N → Fin M → Fin M → K) :=
  ∀ {m n : ℕ} {J : Array4 K m n} {h : I m}, h.val = α → BundleAll.Peak J h →
    FaceCap J h a p b → BundleAll.Crossing D J →
    ∀ z i j, T z i j ≠ D.matrix r i z j → face J h (D.u i) (D.x z) (D.u j) = 0

theorem covered [Infinite K] {r : Fin N} (ind : Independent D.u D.x)
    (bound : p+2 ≤ N) {T : Fin N → Fin M → Fin M → K}
    (bit : ∀ z i j, T z i j = 0 ∨ T z i j = 1)
    (free : FreeEdits D r a p b α T) (cover : Cover D.u D.x T a p b) :
    Pass D r a p b α := by
  intro m n J h eq top cap cross tests
  apply face_ne top
  apply injective D.u D.x T ((cover_iff ind D.hx bound bit).mp cover) bound cap
  intro k l t hk hl ht
  rw [← tests k l t hk hl ht]
  refine sum_congr rfl fun z _ => congrArg (lagrangeWeight D.x z * D.x z^t * ·) ?_
  unfold localTest
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : T z i j = D.matrix r i z j
  · rw [e]
  simp [tested,free eq top cap cross z i j e]

#print axioms row_indep
#print axioms col_indep
#print axioms cover_iff
#print axioms covered
end
end Harborth.EvenStage.Cluster
