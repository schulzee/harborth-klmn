import FourColumnInversionLead

/-! §6, Step 1. The coefficient tensor J includes the row factor s+Y,
recorded by the vanishing diagonal in every coefficient box. -/
namespace Harborth.BasePaper.Spoke.Four
open NoPole Harborth.ParallelSmallOdd Polynomial Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a h : ℕ}

theorem invert (φ : K →+* Fr K) (U : I a h → I a h → K)
    (ne : U ≠ 0) (sp : Supported U) (sym : ∀ p q, U p q = U q p)
    (s : Fin (2*a+1) → K) (T u : Fin 4 → K)
    (hs : Function.Injective s) (hu : Function.Injective u)
    (ns : ∀ r, s r ≠ 0) (nt : ∀ i, T i ≠ 0) (nu : ∀ i, u i ≠ 0)
    (sep : ∀ r i, s r ≠ T i)
    (fs : ∀ r, φ (s r) = cst K (s r)) (ft : ∀ i, φ (T i) = (δ K*cst K (u i))⁻¹)
    (vert : ∀ i r, D1 U (T i) (s r) = 0)
    (adj : ∀ r i t j, i=j ∨ r=t → gridVal U (T i) (s r) (T j) (s t) = 0) :
    ∃ (J : NoPole.Tensor K a 2) (c : Fr K) (P : Coefs K a),
      Reduced U s T u φ c P J ∧ J ≠ 0 ∧ (∀ i j, 2 < i.val+j.val → J i j = 0) ∧
      (∀ i j r, ev _ r r (J i j) = 0) ∧
      (∀ x y z w : K, ev _ y w (NoPole.sample J x z) = ev _ w y (NoPole.sample J z x)) ∧
      ∀ r i t j, i ≠ j → gridVal U (T i) (s r) (T j) (s t) = 0 →
        ev _ (s r) (s t) (NoPole.sample J (u i) (u j)) = 0 := by
  obtain ⟨B,c,reg⟩ := regular_map φ U ne sp sym
  obtain ⟨V,nv,tot,sy,evV⟩ := leading_tensor φ U sp reg s T u hs hu nu ft vert
  have diff (r i) : 1 + s r / T i ≠ 0 := by
    rw [add_comm,← CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr fun h => sep r i (((div_eq_iff (nt i)).mp h).trans (one_mul _))
  have grid (r i t j) := reg_grid φ U reg sp _ _ _ _ _ _ (ft i) (fs r) (ft j) (fs t)
    (nu i) (nu j) (diff r i) (diff t j)
  have van (r i t j) (z : gridVal U (T i) (s r) (T j) (s t) = 0) :
      ev _ (s r) (s t) (NoPole.sample V (u i) (u j)) = 0 := by
    have eq : runP B (u i) (s r) (u j) (s t) = 0 := by
      apply inc_inj
      rw [inc_run,grid,z,map_zero,mul_zero,map_zero]
    rw [evV,eq,eval_zero]
  obtain ⟨J,nj,jtot,jdiag,jsy,fac⟩ := factor s u hs hu V nv tot sy
    (fun i j r t e => van r i t j (adj r i t j e))
  let P : Coefs K a := fun p r j t => project B (s r) (u j) (s t) p
  refine ⟨J,c,P,?_,nj,jtot,jdiag,jsy,?_⟩
  · refine ⟨reg.scalar,fs,ft,vert,fun p q n => (active (sp p q n)).1,?_,?_,?_⟩
    · intro r i t j
      exact (project_run B (s r) (u j) (s t) (cst K (u i))).trans (grid r i t j)
    · intro r j t
      unfold P
      rw [project_run]
      exact pole_value φ U reg sp _ _ _ _ (ns r) (nt j) (nu j) (fs r) (ft j) (fs t) (diff t j)
    · intro r i t j
      unfold P
      rw [project_eval,← evV,fac,map_smul,smul_eq_mul]
  intro r i t j hij z
  have eq := van r i t j z
  rw [fac,map_smul,smul_eq_mul,← CharTwo.sub_eq_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (hu.ne hij))

#print axioms invert
end
end Harborth.BasePaper.Spoke.Four
