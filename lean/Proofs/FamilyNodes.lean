import Orders
import Mathlib.RingTheory.Localization.FractionRing

/- §6 independent nodes. Clear denominators and take one leading
   coefficient, maximizing first the exponent of node a and then b.
   The coefficient argument replaces two successive valuations. -/
namespace Harborth.Family.Nodes
open MvPolynomial
variable {K ι V W : Type} [Field K] [Fintype ι] [Fintype V] [DecidableEq ι]

noncomputable def image (A : ι → W → V → K) (w : ι → V → MvPolynomial ι K)
    (i : ι) (t : W) := ∑ j, C (A i t j) * w i j

theorem leading (w : ι → V → MvPolynomial ι K) (a b : ι) (hw : w ≠ 0) :
    ∃ m : ι →₀ ℕ, (∃ i j, coeff m (w i j) ≠ 0) ∧
    ∀ p : ι →₀ ℕ, (m a < p a ∨ (m a = p a ∧ m b < p b)) →
        ∀ i j, coeff p (w i j) = 0 := by
  classical
  let s := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (w i j).support
  have mem (p : ι →₀ ℕ) : p ∈ s ↔ ∃ i j, coeff p (w i j) ≠ 0 := by
    simp [s,mem_support_iff]
  have non : s.Nonempty := by
    by_contra h
    apply hw
    funext i j
    apply MvPolynomial.ext
    intro p
    rw [Pi.zero_apply, Pi.zero_apply, coeff_zero]
    exact by_contra fun nz => h ⟨p,(mem p).mpr ⟨i,j,nz⟩⟩
  obtain ⟨l,hl,ha⟩ := s.exists_max_image (fun p => p a) non
  obtain ⟨m,hm,hb⟩ := (s.filter (fun p => p a = l a)).exists_max_image (fun p => p b)
    ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩
  obtain ⟨hm,e⟩ := Finset.mem_filter.mp hm
  refine ⟨m,(mem m).mp hm,?_⟩
  intro p hp i j
  by_contra nz
  have hmem := (mem p).mpr ⟨i,j,nz⟩
  have high := ha p hmem
  rcases hp with h | ⟨h,g⟩
  · omega
  · exact (not_lt_of_ge (hb p (Finset.mem_filter.mpr ⟨hmem,h.symm.trans e⟩))) g

theorem polynomial (a b : ι) (ab : a ≠ b) (A : ι → W → V → K)
    (inj : ∀ i (v : V → K), (∀ t, ∑ j, A i t j * v j = 0) → ∀ j, v j = 0)
    (w : ι → V → MvPolynomial ι K)
    (first : ∀ j, ∑ i, X i * w i j = 0)
    (second : ∀ j, ∑ i, (X a - X i) * (X i * w i j) = 0)
    (affine : ∀ i t,
      X a * (image A w i t - image A w b t) =
      X i * (image A w a t - image A w b t) - X b * (image A w a t - image A w i t)) :
    w = 0 := by
  classical
  by_contra nz
  obtain ⟨m,⟨u,v,bad⟩,high⟩ := leading w a b nz
  let e (i : ι) := Finsupp.single i (1 : ℕ)
  have vanish (p : ι →₀ ℕ) (i : ι) (hi : i ≠ a) (hp : m a < p a)
      (f : MvPolynomial ι K) (hf : ∀ q : ι →₀ ℕ, m a < q a → coeff q f = 0) :
      coeff p (X i * f) = 0 := by
    rw [coeff_X_mul']
    split
    · apply hf
      simpa [Finsupp.single_apply,hi]
    · rfl
  have step (i : ι) (hi : i ≠ a) (j : V) (p : ι →₀ ℕ) (hp : m a < p a) :
      coeff p (X i * w i j) = 0 :=
    vanish p i hi hp _ (fun q h => high q (.inl h) i j)
  have ma : m a < (e a + m) a := by simp [e]
  have mab : m a < (e a + (e b + m)) a := by simp [e, Ne.symm ab]
  have za (j) : coeff m (w a j) = 0 := by
    have h := congrArg (coeff (e a + m)) (first j)
    rw [coeff_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ a),coeff_zero] at h
    · simpa [e,coeff_X_mul] using h
    · exact fun i _ hi => step i hi j _ ma
  have zb (j) : coeff m (w b j) = 0 := by
    have h := congrArg (coeff (e a + (e b + m))) (second j)
    rw [coeff_sum,Finset.sum_eq_single_of_mem b (Finset.mem_univ b),coeff_zero] at h
    · rw [sub_mul,coeff_sub,vanish _ b (Ne.symm ab) mab _ (step b (Ne.symm ab) j),sub_zero] at h
      simpa [e,coeff_X_mul] using h
    · intro i _ hi
      by_cases ia : i = a
      · simp [ia]
      rw [sub_mul,coeff_sub,vanish _ i ia mab _ (step i ia j),sub_zero]
      change coeff (Finsupp.single a 1 + _) _ = 0
      rw [coeff_X_mul, coeff_X_mul']
      split
      · apply high
        right
        simp [e,ia,hi,Ne.symm ab]
      · rfl
  have img (i t) (p : ι →₀ ℕ) (hp : m a < p a) : coeff p (image A w i t) = 0 := by
    simp [image,coeff_sum,coeff_C_mul, high p (.inl hp)]
  have diff (i t) (p : ι →₀ ℕ) (hp : m a < p a) :
      coeff p (image A w a t - image A w i t) = 0 := by
    rw [coeff_sub,img _ _ _ hp,img _ _ _ hp,sub_zero]
  by_cases ua : u = a
  · exact bad (ua ▸ za v)
  apply bad
  apply inj u (fun j => coeff m (w u j)) _ v
  intro t
  have h := congrArg (coeff (e a + m)) (affine u t)
  rw [coeff_sub,vanish _ u ua ma _ (diff b t),vanish _ b (Ne.symm ab) ma _ (diff u t)] at h
  simpa [e,coeff_X_mul,coeff_sub,image,coeff_sum,coeff_C_mul,zb] using h

#print axioms polynomial
end Harborth.Family.Nodes
