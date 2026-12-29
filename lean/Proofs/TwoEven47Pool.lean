import TwoEven47Eval
import TwoEven47Level

namespace Harborth.TwoEven47
open Even47 Module Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d n t : ℕ}

theorem constant_dim {k I : Type} [Field k] [Fintype I]
    {y : Fin n → k} (hy : Function.Injective y) (ht : t ≤ n) (W : Submodule k (I → k)) :
    finrank k (space y (fun _ => W) t) = t * finrank k W := by
  let z : Fin t → k := y ∘ Fin.castLE ht
  have hz : Function.Injective z := hy.comp (Fin.castLE_injective ht)
  have eq : space y (fun _ => W) t = space z (fun _ => W) t := by
    apply Submodule.ext
    intro f
    rw [mem_space,mem_space]
    constructor
    · exact fun h => ⟨h.1,fun i => h.2 (Fin.castLE ht i)⟩
    · intro h
      have h' := inside_of_nodes hz h.1 (by simp) h.2
      exact ⟨h.1,fun i => mem_inside.mp h' (y i)⟩
  rw [eq]
  have h := space_dim hz (fun _ => W)
  simp at h
  exact (congrArg (fun r => finrank k (space z (fun _ => W) r)) (Fintype.card_fin t).symm).trans h

theorem zeroA_dim (a d : ℕ) :
    a*d*(a+d) ≤ finrank (K a d) (LinearMap.ker (zeroA a d 0).mulVecLin) + 2*a*d := by
  have h := (zeroA a d 0).mulVecLin.finrank_range_add_finrank_ker
  have u := (LinearMap.range (zeroA a d 0).mulVecLin).finrank_le
  simp only [finrank_pi,Box,A,Fintype.card_prod,Fintype.card_fin,Nat.sub_zero] at h u
  rw [mul_assoc]
  rw [← h,add_comm]
  exact Nat.add_le_add_left u _

theorem zeroB_dim (a d : ℕ) :
    a*d*(a+d) ≤ finrank (K a d) (LinearMap.ker (zeroB a d 0).mulVecLin) + 2*a*d := by
  have h := (zeroB a d 0).mulVecLin.finrank_range_add_finrank_ker
  have u := (LinearMap.range (zeroB a d 0).mulVecLin).finrank_le
  simp only [finrank_pi,Box,A,Fintype.card_prod,Fintype.card_fin,Nat.sub_zero] at h u
  rw [mul_assoc,show 2*a*d = 2*d*a by ring]
  rw [← h,add_comm]
  exact Nat.add_le_add_left u _

abbrev PoolA (y : Fin n → K a d) (t : ℕ) :=
  space y (fun _ => LinearMap.ker (zeroA a d 0).mulVecLin) t
abbrev PoolB (y : Fin n → K a d) (t : ℕ) :=
  space y (fun _ => LinearMap.ker (zeroB a d 0).mulVecLin) t

theorem pool_dim {y : Fin n → K a d} (hy : Function.Injective y) (ht : t ≤ n) :
    tau a d n ≤ (finrank (K a d) (PoolA y t):ℤ) + finrank (K a d) (PoolB y (n-t)) := by
  rw [PoolA,PoolB,constant_dim hy ht,constant_dim hy (Nat.sub_le ..)]
  have h₁ := Nat.mul_le_mul_left t (zeroA_dim a d)
  have h₂ := Nat.mul_le_mul_left (n-t) (zeroB_dim a d)
  zify [ht] at h₁ h₂
  push_cast
  rw [Int.natCast_sub ht]
  unfold tau
  linarith only [h₁,h₂]

#print axioms pool_dim
end
end Harborth.TwoEven47

namespace Harborth.TwoEven47
open Module Finset
noncomputable section
variable {k I V : Type} [Field k] [Fintype I] [AddCommGroup V] [Module k V]
    (w : I → k) (S T : Submodule k V) [FiniteDimensional k S] [FiniteDimensional k T]

def diagForm : LinearMap.BilinForm k (I → k) :=
  LinearMap.mk₂ _ (fun x y => ∑ i, w i * x i * y i)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)

theorem bound_pair (hw : ∀ i, w i ≠ 0) (e : V →ₗ[k] (I → k))
    (h : ∀ f ∈ S, ∀ g ∈ T, ∑ i, w i * e f i * e g i = 0) :
    finrank k S + finrank k T ≤ Fintype.card I +
      (finrank k (S ⊓ LinearMap.ker e : Submodule k V) +
        finrank k (T ⊓ LinearMap.ker e : Submodule k V)) := by
  classical
  have hz : LinearMap.ker (diagForm w) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    funext i
    simpa [diagForm,Pi.single_apply,hw] using LinearMap.congr_fun hf (Pi.single i 1)
  have ht : T.map e ≤ (diagForm w).orthogonal (S.map e) := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨f,hf,rfl⟩
    exact h f hf g hg
  have pair := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=diagForm w) (S.map e)
  rw [hz,inf_bot_eq,finrank_bot,add_zero,finrank_pi] at pair
  have rank (U : Submodule k V) [FiniteDimensional k U] :
      finrank k (U.map e) + finrank k (U ⊓ LinearMap.ker e : Submodule k V) = finrank k U := by
    have r := (e.domRestrict U).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict] at r
    have m : (LinearMap.ker (e.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker e := by
      apply Submodule.ext
      intro x
      exact ⟨by rintro ⟨y,h,rfl⟩; exact ⟨y.property,h⟩,
        fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
    rw [← m,Submodule.finrank_map_subtype_eq]
    exact r
  have h₁ := rank S
  have h₂ := rank T
  have h₃ := Submodule.finrank_mono ht
  omega

#print axioms bound_pair
end
end Harborth.TwoEven47
