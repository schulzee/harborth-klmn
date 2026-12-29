import NineSelection
import NineAcross
import NineDirectionEval
import NineWordDefs

/-! At most one extra target for each matched slice. -/
namespace Harborth.EvenStage.Nine
open Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {u : Ix → K} (ind : AlgebraicIndependent (ZMod 2) u) {O : Finset Ix}
set_option maxHeartbeats 1000000

def OnSupport (u : Ix → K) (M : Mask) (v : Fin 3 → K) (O : Finset Ix) :=
    ∃ c b : Ix → Bool, ∀ i j, i ≠ j → j ∉ O → (∑ e, v e * u i ^ e.val) ≠ 0 →
      M i j = (c i ^^ b j)

include ind
lemma sparse_on {M : Mask} {v : Fin 3 → K} (ho : O.card ≤ 1)
    (ker : Kernel u M O 0 v) (sp : Sparse M O) : OnSupport u M v O := by
  obtain ⟨S,size,g⟩ := sp
  obtain ⟨c,b,e⟩ := kernel_root u ind M O ho 0 v (by decide) ker S size g
  exact ⟨c,b,fun i j ij hj ne => e i j ij (by simp [ne]) hj⟩

lemma one_more (M : Mask) (v : Fin 3 → K) (ho : O.card ≤ 1)
    (ker : Kernel u M O 0 v) : ∃ j, OnSupport u M v (insert j O) := by
  by_cases ne : v = 0
  · exact ⟨0,fun _ => false,fun _ => false,by simp [ne]⟩
  rcases local_quadratic u ind (fun _ : Unit => M) O ho 0 v ne (fun _ => ker) with
    ⟨S,h,g⟩|⟨j,_,g⟩
  · obtain ⟨c,b,e⟩ := sparse_on ind ho ker ⟨S,h,g ()⟩
    exact ⟨0,c,b,fun i j ij hj => e i j ij (fun h => hj (mem_insert_of_mem h))⟩
  · obtain ⟨c,b,e⟩ := g ()
    exact ⟨j,c,b,fun i j ij hj _ => e i j ij (notMem_empty _) hj⟩

def Reference (u : Ix → K) (M : Fin 10 → Mask) (Q : Fin 10 → Fin 3 → K) :=
  ∃ (S : Finset (Fin 10)) (O : Finset Ix) (B : Mask),
    6 ≤ S.card ∧ O.card ≤ 1 ∧ (∀ a, Kernel u (diff (M a) B) O 0 (Q a)) ∧
    ∀ a ∈ S, Sparse (diff (M a) B) O

theorem collect (M : Fin 10 → Mask) (Q : Fin 10 → Fin 3 → K) (h : Reference u M Q) :
    ∃ T : Finset Ix, T.card ≤ 5 ∧ ∃ B : Mask, ∀ a, OnSupport u (diff (M a) B) (Q a) T := by
  obtain ⟨S,O,B,size,ho,all,g⟩ := h
  choose j hj using fun a => one_more ind _ _ ho (all a)
  let U := univ \ S
  let T := O ∪ U.image j
  have le : U.card ≤ 4 := by
    have z := card_sdiff_add_card_eq_card (subset_univ S)
    simp only [card_univ,Fintype.card_fin] at z
    unfold U;omega
  refine ⟨T,(card_union_le _ _).trans (by have : (U.image j).card ≤ U.card := card_image_le;omega),B,?_⟩
  intro a
  by_cases ha : a ∈ S
  · obtain ⟨c,b,e⟩ := sparse_on ind ho (all a) (g a ha)
    exact ⟨c,b,fun i k ik hk => e i k ik (fun h => hk (mem_union_left _ h))⟩
  obtain ⟨c,b,e⟩ := hj a
  refine ⟨c,b,fun i k ik hk => e i k ik (fun h => hk ?_)⟩
  rcases mem_insert.mp h with rfl|h
  · exact mem_union_right _ (mem_image_of_mem _ (show a ∈ U by simp [U,ha]))
  · exact mem_union_left _ h

lemma repeat_kernel [Infinite K] (s : Fin 10 → K) (inj : Function.Injective s) (M : Fin 10 → Mask)
    (P : Fin 3 → Fin 3 → K) (L : Fin 3 → Out → K)
    (eq : ∀ a, obs u (M a) ∅ 0 3 (Eight.atY P (s a)) = Eight.atY L (s a))
    (S : Finset (Fin 10)) (sz : 3 ≤ S.card) (B : Mask)
    (hg : ∀ a ∈ S, Gauge (diff (M a) B) ∅ ∅) (a : Fin 10) :
    Kernel u (diff (M a) B) ∅ 0 (Eight.atY P (s a)) := by
  apply ker_diff ind.injective
  let R (i : Fin 3) := L i - obs u B ∅ 0 3 (P i)
  have rel (b) : Eight.atY R (s b) =
      obs u (diff (M b) B) ∅ 0 3 (Eight.atY P (s b)) := by
    rw [obs_diff,eq]
    simp only [Eight.atY,R,map_sum,map_smul,smul_add,sum_add_distrib,CharTwo.sub_eq_add]
  have vanish (b) (hb : b ∈ S) : Eight.atY R (s b) = 0 := by
    obtain ⟨N,hn,e⟩ := Direction.normalize ind.injective (by simp) _ _ (hg b hb)
    rw [rel,e]
    funext t
    simp only [obs_apply,project,LinearMap.coe_mk,AddHom.coe_mk,raw]
    simp [hn _ _ (notMem_empty _)]
  let e := (Fintype.equivFin S).symm
  have hi := inj.comp (Subtype.val_injective.comp e.injective)
  have z : R = 0 := funext <| ParallelSmallOdd.series_inj hi (c:=R)
    (by simp;omega) (fun i => vanish _ (e i).property)
  have w := rel a
  rw [z,obs_diff,show Eight.atY (0 : Fin 3 → Out → K) (s a) = 0 by simp [Eight.atY]] at w
  exact CharTwo.add_eq_zero.mp w.symm

#print axioms collect
#print axioms repeat_kernel
end
end Harborth.EvenStage.Nine
