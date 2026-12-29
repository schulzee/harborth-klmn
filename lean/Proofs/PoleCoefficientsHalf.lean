import PoleCoefficientsSquare
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d i L : ℕ}
    (D : Data K (2*a+1) (2*d)) {W : Func K}

def Allowed (a d L i f e g h : ℕ) :=
  Fits a d i f e g h ∧ f+i < d+L ∧ g+i < d+L

def Alternating (a d L i : ℕ) : Submodule K (Func K) :=
  Submodule.span K {W | ∃ f e g h, Allowed a d L i f e g h ∧
    W = mono f e g h + mono g h f e}

lemma low_alt [CharP K 2] {J : Coeff K a d L} (h : Low J) :
    eval J ∈ Alternating a d L 0 := by
  have eq : eval J = ∑ z, J z • (mono z.val.1.1.val z.val.1.2.val z.val.2.1.val z.val.2.2.val +
      mono z.val.2.1.val z.val.2.2.val z.val.1.1.val z.val.1.2.val : Func K) := by
    funext u s v y
    simp only [eval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mono,alt,term,
      mul_assoc,CharTwo.sub_eq_add]
  rw [eq]
  apply Submodule.sum_mem
  intro z _
  by_cases hz : J z = 0
  · rw [hz,zero_smul]; exact Submodule.zero_mem _
  obtain ⟨he,hh⟩ := h z hz
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨_,_,_,_,?_,rfl⟩
  have h' := z.property
  simp only [orig,caps] at h'
  unfold Allowed Fits; omega

lemma alt_room (h : W ∈ Alternating a d L i) : W ∈ Room a d i := by
  suffices Alternating (K:=K) a d L i ≤ Room a d i from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨f,e,g,t,h,rfl⟩
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨_,_,_,_,h.1,rfl⟩
  · apply Submodule.subset_span
    refine ⟨_,_,_,_,?_,rfl⟩
    unfold Allowed Fits at h; unfold Fits; omega

lemma alt_box (h : W ∈ Alternating a d L i) : W ∈ Box a (2*d-2) := by
  have : Room (K:=K) a d i ≤ Box a (2*d-2) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,e,g,t,h,rfl⟩
    apply Submodule.subset_span
    refine ⟨_,_,_,_,?_,?_,rfl⟩ <;> unfold Fits at h <;> omega
  exact this (alt_room h)

def functional (W : Func K) : Func K →ₗ[K] K :=
  (D.quad D.lift).comp (LinearMap.mul K (Func K) (fun u s v y => (u-v)*(s-y)*W u s v y))

lemma functional_mono (W : Func K) (f e g h : ℕ) :
    functional D W (mono f e g h) = raw D f g e h (fun u s v y => (u-v)*W u s v y) := by
  simp only [functional,raw,LinearMap.comp_apply,LinearMap.mul_apply']
  congr 1; funext u s v y
  simp only [Pi.mul_apply]; ring

lemma choose_half (alt : W ∈ Alternating a d L i)
    (keys : ∀ f e g h, Allowed a d L i f e g h → f ≤ g →
      functional D W (mono f e g h) = 0 ∨ functional D W (mono g h f e) = 0) :
    ∃ N ∈ Room a d i, Half W N ∧ D.quad D.lift (halfKey W N) = 0 := by
  let M := Room (K:=K) a d i ⊓ LinearMap.ker (functional D W)
  let S := LinearMap.id (R:=K) (M:=Func K) + EvenStage.flip
  have le : Alternating (K:=K) a d L i ≤ M.map S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,e,g,h,hf,rfl⟩
    have hf' : Allowed a d L i g h f e := by
      unfold Allowed Fits at hf ⊢; omega
    have opt : functional D W (mono f e g h) = 0 ∨ functional D W (mono g h f e) = 0 := by
      rcases le_total f g with hfg|hgf
      · exact keys _ _ _ _ hf hfg
      · exact (keys _ _ _ _ hf' hgf).symm
    rcases opt with x|x
    · refine ⟨mono f e g h,⟨Submodule.subset_span ⟨_,_,_,_,hf.1,rfl⟩,x⟩,?_⟩
      funext u s v y
      change mono f e g h u s v y + mono f e g h v y u s = _
      simp only [Pi.add_apply,mono]; ring
    · refine ⟨mono g h f e,⟨Submodule.subset_span ⟨_,_,_,_,hf'.1,rfl⟩,x⟩,?_⟩
      funext u s v y
      change mono g h f e u s v y + mono g h f e v y u s = _
      simp only [Pi.add_apply,mono]; ring
  obtain ⟨N,⟨hn,hz⟩,he⟩ := le alt
  refine ⟨N,hn,?_,hz⟩
  intro u s v y; rw [← he]; rfl

theorem initial_half (alt : W ∈ Alternating a d L 0) (keys : Tiers D L W) :
    ∃ N ∈ Room a d 0, Half W N ∧ D.quad D.lift (halfKey W N) = 0 := by
  apply choose_half D alt
  intro f e g h allowed hfg
  unfold Allowed Fits at allowed
  left; rw [functional_mono]
  exact keys (g+1-d) (by omega) _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem next_half {U : Func K} (alt : W ∈ Alternating a d L (i+1))
    (div : U = fun u s v y => (u-v)*W u s v y)
    (test : Tests D U a) (edge : ∀ p ≤ d, ∀ q < d, raw D p q (a-1) (a-1) U = 0) :
    ∃ N ∈ Room a d (i+1), Half W N ∧ D.quad D.lift (halfKey W N) = 0 := by
  apply choose_half D alt
  intro f e g h allowed hfg
  unfold Allowed Fits at allowed
  rw [functional_mono,functional_mono,← div]
  by_cases he : e+2 ≤ a
  · left; exact test f g e h (by omega) (by omega) he (by omega)
  by_cases hh : h+2 ≤ a
  · right; exact test g f h e (by omega) (by omega) hh (by omega)
  left
  rw [show e = a-1 by omega,show h = a-1 by omega]
  exact edge _ (by omega) _ (by omega)
end
end Harborth.PoleCoefficients
