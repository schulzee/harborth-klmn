import SpokeNoPoleSample
namespace Harborth.BasePaper.Spoke.Four
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole
noncomputable section
variable {K : Type} [Field K] {a : ℕ}

lemma eval_eq (p : Box K a) (x y : K) : ev _ x y p = core p x y := by
  simp only [ev_apply,Paper1.evalBiv,core,series,Finset.mul_sum,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma diag_extend {s : Fin (2*a+1) → K} (hs : Function.Injective s)
    (f : Box K a) (h : ∀ i, ev _ (s i) (s i) f = 0) : ∀ r, ev _ r r f = 0 := by
  cases a with
  | zero =>
    intro r
    simpa [ev_apply,Paper1.evalBiv] using h 0
  | succ b =>
    change Fin (2*b+3) → K at s
    obtain ⟨⟨q,c⟩,rfl⟩ := assemble_surj hs f
    obtain rfl := strip hs h
    intro x
    simp [diag_eval]

lemma diag_samples {s : Fin (2*a+1) → K} {u : Fin 4 → K}
    (hs : Function.Injective s) (hu : Function.Injective u) (V : NoPole.Tensor K a 3)
    (zero : ∀ i j r t, i=j ∨ r=t → ev _ (s r) (s t) (sample V (u i) (u j)) = 0) :
    (∀ i, sample V (u i) (u i) = 0) ∧ (∀ i j r, ev _ r r (V i j) = 0) := by
  constructor
  · intro i
    funext k l
    exact core_inj hs (A:=sample V (u i) (u i))
      (fun r t => (eval_eq _ _ _).symm.trans (zero i i r t (.inl rfl))) k l
  · intro i j
    apply diag_extend hs
    intro r
    let U := fun i j => ev _ (s r) (s r) (V i j)
    have z (k l) : core (h:=3) U (u k) (u l) = 0 := by
      have h' := zero k l r r (.inr rfl)
      rw [sample_eq] at h'
      simpa only [core,series,U,map_sum,map_smul] using h'
    exact series_inj hu (m:=4) le_rfl (c:=U i) (fun l =>
      series_inj hu (m:=4) le_rfl (c:=fun p => series (U p) (u l)) (fun k => z k l) i) j

lemma cancel_sym [CharP K 2] [Infinite K] (V : NoPole.Tensor K a 3) (J : NoPole.Tensor K a 2)
    (sym : ∀ x y z w : K, ev _ y w (sample V x z) = ev _ w y (sample V z x))
    (fac : ∀ x z, sample V x z = (x+z) • sample J x z) :
    ∀ x y z w : K, ev _ y w (sample J x z) = ev _ w y (sample J z x) := by
  intro x y z w
  let F (r : K) := ev _ y w (sample J r z) - ev _ w y (sample J z r)
  have off (r : K) (hr : r ≠ z) : F r = 0 := by
    have h := sym r y z w
    rw [fac,fac,add_comm z r,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    have hn : r+z ≠ 0 := (CharTwo.sub_eq_add r z) ▸ sub_ne_zero.mpr hr
    exact sub_eq_zero.mpr (mul_left_cancel₀ hn h)
  let c (i : Fin 3) := ev _ y w (series (J i) z) - ev _ w y (series (fun j => J j i) z)
  have cf (r : K) : series c r = F r := by
    unfold F
    rw [sample_flip J z r,sample_eq,sample_eq]
    simp only [core,series,c,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]
  let _ : Infinite (↥({z}ᶜ : Set K)) := (Set.finite_singleton z).infinite_compl.to_subtype
  let u := Infinite.natEmbedding (↥({z}ᶜ : Set K))
  let g : Fin 3 → K := fun i => (u i.val).val
  have hg : Function.Injective g := fun _ _ h => Fin.ext (u.injective (Subtype.ext h))
  have hc : ∀ i, c i = 0 := series_inj hg le_rfl (c:=c) (fun i =>
    (cf _).trans (off _ (u i.val).property))
  apply sub_eq_zero.mp
  change F x = 0
  rw [← cf]
  simp [series,hc]

#print axioms diag_samples
#print axioms cancel_sym
end
end Harborth.BasePaper.Spoke.Four
