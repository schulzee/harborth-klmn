import NineDirectionDouble
namespace Harborth.EvenStage.Nine.Direction
open Finset
noncomputable section
variable {K I : Type} {n : ℕ} [Field K] [CharP K 2] {u : Ix → K} {O : Finset Ix}
  {M : I → Mask} {s : I → K} {P : Fin n → Fin 3 → K} {L : Fin n → Out → K}

lemma project_system
    (eq : ∀ a, obs u (M a) ∅ 0 3 (Eight.atY P (s a)) = Eight.atY L (s a))
    (O : Finset Ix) (Z : Mask) :
    ∃ W : Fin 2 → Coef K n, ∀ a r, pair u O (diff (M a) Z) (Eight.atY P (s a)) r =
      Eight.atY (W r) (s a) := by
  let keep (t : Position) := t.1 ∉ O ∧ t.2.1 ∉ O ∧ t.2.2 ∉ O
  classical
  refine ⟨fun r i t => (if keep t then L i (r,t) else 0) + obs u Z O 0 3 (P i) (r,t),?_⟩
  intro a r
  funext t
  have e : obs u (M a) O 0 3 (Eight.atY P (s a)) (r,t) =
      if keep t then Eight.atY L (s a) (r,t) else 0 := by
    rw [← eq]
    simp only [obs_apply,project,LinearMap.coe_mk,AddHom.coe_mk,keep]
    simp
  simp only [pair,obs_diff,Pi.add_apply,e]
  by_cases h : keep t <;>
    simp [h,Eight.atY,map_sum,Finset.sum_apply,mul_add,sum_add_distrib]

lemma finish (inj : Function.Injective u) (ho : O.card ≤ 1)
    (Z B : Mask) (w : ∀ a r, pair u O (diff (M a) Z) (Eight.atY P (s a)) r =
      pair u O B (Eight.atY P (s a)) r) :
    ∀ a, Kernel u (diff (M a) (diff Z B)) O 0 (Eight.atY P (s a)) := by
  intro a
  apply (obs_zero inj ho _ _).mp
  rw [show diff (M a) (diff Z B) = diff (diff (M a) Z) B by
    funext i j; simp [diff],obs_diff]
  have e : obs u (diff (M a) Z) O 0 3 (Eight.atY P (s a)) =
      obs u B O 0 3 (Eight.atY P (s a)) := by
    funext t; exact congrFun (w a t.1) t.2
  rw [e,CharTwo.add_self_eq_zero]

lemma gauge_finish {A Z B : Mask} {U V W : Finset Ix}
    (g : Gauge (diff A Z) U O) (supp : Supported B V) (hu : U ⊆ W) (hv : V ⊆ W) :
    Gauge (diff A (diff Z B)) W O := by
  obtain ⟨x,y,e⟩ := g
  refine ⟨x,y,fun i j ne hw hj => ?_⟩
  simpa only [diff,supp i j (fun h => hw (hv h)),Bool.xor_false] using
    e i j ne (fun h => hw (hu h)) hj

#print axioms finish
end
end Harborth.EvenStage.Nine.Direction
