import NineAffineSource
import NineAffineCommon
import NineQuot

namespace Harborth.EvenStage.Nine.Affine
open Finset Harborth.EvenStage.Ten.Discrepancy
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {u : Ix → K} {δ : ℕ} {M N : Mask} {i k : Ix}
set_option maxHeartbeats 1600000

omit [Algebra (ZMod 2) K] in
lemma obs_same (hu : Function.Injective u) (Q : Fin 2 → K) :
    obs u M ∅ δ 2 Q = obs u N ∅ δ 2 Q ↔ Kernel u (diff M N) ∅ δ Q := by
  rw [← obs_zero hu (by simp),obs_diff,CharTwo.add_eq_zero]

omit [Algebra (ZMod 2) K] in
lemma common_vector (hu : Function.Injective u) (cap : δ ≤ 2)
    (g : Gauge M {i} ∅) : Kernel u M ∅ δ ![u i,1] := by
  apply root_kernel hu (by omega)
  obtain ⟨a,b,e⟩ := g
  refine ⟨a,b,fun p j pj hp hj => e p j pj ?_ hj⟩
  rw [mem_singleton]
  rintro rfl
  exact hp (by simp [CharTwo.add_self_eq_zero])

variable [Infinite K]

theorem reference (ind : AlgebraicIndependent (ZMod 2) u) (cap : δ ≤ 2)
    (F : Subfield K) (hu : ∀ i, u i ∈ F) (s : Fin 10 → K) (hs : AlgebraicIndependent F s)
    (B : Fin 10 → Mask) (P : Slice K) (hp : P ≠ 0) (L : Fin 3 → Out → K)
    (eq : ∀ a, obs u (B a) ∅ δ 2 (atCol P (s a)) = Eight.atY L (s a)) :
    ∃ b, ∀ a, Kernel u (diff (B a) (B b)) ∅ δ (atCol P (s a)) := by
  let T (a) := obs u (B a) ∅ δ 2
  have ht : ∀ a v, (∀ i, v i ∈ F) → ∀ j, T a v j ∈ F :=
    fun a => obs_mem F hu (B a)
  obtain ⟨S,sz,pairs⟩ := Eight.unmatched F s hs T ht P hp L eq
  rw [Fintype.card_fin] at sz
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
  let W (a) := diff (B a) (B r)
  have sing (a) (ha : a ∈ S) : ∃ v ≠ 0, Kernel u (W a) ∅ δ (v : Fin 2 → K) := by
    obtain ⟨v,nz,e⟩ := pairs a ha r hr
    exact ⟨v,nz,(obs_same ind.injective v).mp e⟩
  have pair (a) (ha : a ∈ S) (b) (hb : b ∈ S) :
      ∃ v ≠ 0, Kernel u (rowDiff (W a) (W b)) ∅ δ (v : Fin 2 → K) := by
    obtain ⟨v,nz,e⟩ := pairs a ha b hb
    refine ⟨v,nz,(obs_same ind.injective (M:=W a) (N:=W b) v).mp ?_⟩
    unfold W
    rw [obs_diff,obs_diff]
    exact congrArg (fun y => y + T r v) e
  obtain ⟨i,gi⟩ := common_source ind cap W S sing pair
  let v : Fin 2 → K := ![u i,1]
  have nz : v ≠ 0 := fun e => one_ne_zero (congrFun e 1)
  have com (a) (ha : a ∈ S) : T a v = T r v :=
    (obs_same ind.injective v).mpr (common_vector ind.injective cap (gi a ha))
  obtain ⟨b,hb⟩ := common_kernel F s hs T ht P L eq S (by omega) r hr v nz com
  exact ⟨b,fun a => (obs_same ind.injective _).mp ((eq a).trans (hb a).symm)⟩

#print axioms reference
end
end Harborth.EvenStage.Nine.Affine
