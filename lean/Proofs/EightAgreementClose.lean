import EightAgreementCommon
import EightAgreementImage
import EightAgreementReference
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}
set_option maxHeartbeats 2400000

variable [CharP K 2] [Infinite K] [Algebra (ZMod 2) K]
  (D : Data K (2*m+1) 8) (M : Row m → Mask) (P : Poly K m)
  (hm : 4 ≤ m) (le : m ≤ 5) (F : Subfield K) (hu : ∀ i, D.u i ∈ F)
  (hs : AlgebraicIndependent F D.x) (ind : AlgebraicIndependent (ZMod 2) D.u)
  (hp : P ≠ 0) (em : emom D M P)
include hm le hu hs ind hp em

theorem agree_of_comparison (zero : ∀ N, A D.u N = 0 → Gauge N ∅ ∅)
    (cmp : Comparison D.u) : Agreement D M P := by
  obtain ⟨L,eq⟩ := across D M P hm em
  let T := fun a => A D.u (M a)
  have ht := fun a => A_mem F hu (M a)
  obtain ⟨S,sz,pairs⟩ := unmatched F D.x hs T ht (coeff P) (coeff_ne hp) L eq
  rw [Fintype.card_fin] at sz
  have large : 2*(m-2) ≤ S.card := by omega
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
  let B a := diff (M a) (M r)
  have sub (a) : A D.u (B a) = T a - T r := A_diff _ _ _
  have sing (a) (ha : a ∈ S) : ∃ v ≠ 0, A D.u (B a) v = 0 := by
    obtain ⟨v,nv,e⟩ := pairs a ha r hr
    exact ⟨v,nv,by rw [sub,LinearMap.sub_apply,e,sub_self]⟩
  have same (a) (ha : a ∈ S) (b) (hb : b ∈ S) :
      ∃ v ≠ 0, A D.u (B a) v = A D.u (B b) v := by
    obtain ⟨v,nv,e⟩ := pairs a ha b hb
    exact ⟨v,nv,by rw [sub,sub,LinearMap.sub_apply,LinearMap.sub_apply,e]⟩
  rcases classify D.hu zero cmp B S sing same with ⟨v,nv,all⟩|⟨j,g⟩
  · have com (a) (ha : a ∈ S) : T a v = T r v := by
      have z := all a ha
      rwa [sub,LinearMap.sub_apply,sub_eq_zero] at z
    obtain ⟨b,hb⟩ := common_kernel F D.x hs T ht (coeff P) L eq S large r hr v nv com
    apply agreement_of_covered D M P b
    refine reference ind F hu D.x hs _ _ zero (coeff_ne hp) (by omega) ?_
    intro a
    rw [A_diff,LinearMap.sub_apply,eq,sub_eq_zero]
    exact (hb a).symm
  let R (i) := L i - T r (coeff P i)
  have out (a) : A D.u (B a) (atY (coeff P) (D.x a)) = atY R (D.x a) := by
    rw [sub,LinearMap.sub_apply]
    change A D.u (M a) _ - _ = _
    rw [eq]
    simp only [R,atY,map_sum,map_smul,smul_sub,sum_sub_distrib]
  have ker := extend_mass D.hx (show m-2 ≤ S.card by omega) D.hu (coeff P) B R out j g
  apply agreement_of_covered D M P r
  refine collect ind B _ (univ \ S) (O:={j}) (by simp) ?_ (fun a _ => ker a) ?_
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_singleton]
    omega
  intro a ha
  have mem : a ∈ S := by simpa using ha
  exact on_gauge (g a mem)

#print axioms agree_of_comparison
end
end Harborth.EvenStage.Eight
