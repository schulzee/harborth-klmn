import NineCollect
import NineDirection
import NineWord
import NineWords
import NineLargeTarget

/-! Construct the common reference mask for quadratic interpolation on ten slices. -/
namespace Harborth.EvenStage.Nine
open Finset
variable {K : Type} [Field K] [CharP K 2] [Infinite K] [Algebra (ZMod 2) K]
set_option maxHeartbeats 1500000

theorem quadratic_reference
    (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (F : Subfield K) (hu : ∀ i, u i ∈ F)
    (s : Fin 10 → K) (hs : AlgebraicIndependent F s)
    (M : Fin 10 → Mask) (P : Fin 3 → Fin 3 → K) (L : Fin 3 → Out → K)
    (eq : ∀ a, obs u (M a) ∅ 0 3 (Eight.atY P (s a)) = Eight.atY L (s a))
    (ne : P ≠ 0) : Reference u M (fun a => Eight.atY P (s a)) := by
  classical
  obtain ⟨S,size,no,g⟩ := selection u ind F hu s hs M P L eq ne
  have sz : 6 ≤ S.card := by omega
  by_cases sparse : ∀ a ∈ S, ∀ b ∈ S, Sparse (diff (M a) (M b)) ∅
  · obtain ⟨W,Z,dist,align,triangle⟩ := words u ind M S sz sparse
    rcases trichotomy W S size dist with ⟨X,hX⟩|⟨X,U,hU,hX⟩|⟨a,ha,freq⟩|⟨B,sub,dis,tr⟩
    · have one : ∀ a ∈ S, ∃ i, Gauge (diff (M a) (diff Z X)) {i} ∅ := by
        intro a ha
        obtain ⟨V,v,_,k⟩ := exists_subsuperset_card_eq (subset_univ _) (hX a ha) (by decide)
        obtain ⟨i,rfl⟩ := card_eq_one.mp k
        exact ⟨i,Large.weaken (align a ha X) v (Subset.refl _)⟩
      obtain ⟨C,ker,small⟩ := one_direction u ind F hu s hs M P L eq S sz ∅ (by simp) (diff Z X) one
      exact ⟨S,∅,C,sz,by simp,ker,small⟩
    · obtain ⟨C,ker,small⟩ := two_positions u ind F hu s hs M P L eq S sz ∅ (by simp) (diff Z X)
        U hU (fun a ha => Large.weaken (align a ha X) (hX a ha) (Subset.refl _))
      exact ⟨S,∅,C,sz,by simp,ker,small⟩
    · refine ⟨S,∅,diff Z (W a),sz,by simp,repeat_kernel ind s hs.injective M P L eq _ freq _ ?_,
        fun b hb => ⟨_,dist b hb a ha,align b hb (W a)⟩⟩
      intro b hb
      obtain ⟨hb,e⟩ := mem_filter.mp hb
      simpa [differ,e] using align b hb (W a)
    · exfalso
      apply no B sub dis
      · intro i; obtain ⟨a,ha,_⟩ := tr i; exact ⟨a,ha⟩
      intro i v hv
      obtain ⟨a,ha,b,hb,c,hc,count⟩ := tr i
      exact triangle a (sub i ha) b (sub i hb) c (sub i hc) count v
        (ker_diff ind.injective (hv a ha b hb)) (ker_diff ind.injective (hv a ha c hc))
  · push Not at sparse
    obtain ⟨a,ha,b,hb,bad⟩ := sparse
    obtain ⟨j,one⟩ := large_target (M:=M) (S:=S) g ha hb bad
    obtain ⟨C,ker,small⟩ := one_direction u ind F hu s hs M P L eq S sz {j} (by simp) (M a) one
    exact ⟨S,{j},C,sz,by simp,ker,small⟩

#print axioms quadratic_reference
end Harborth.EvenStage.Nine
