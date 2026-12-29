import CubicAllmomWeighted
import CubicMomentCollapse
import CubicKmom
import CubicValDefs

/-! §6, equations (allmom) and (kmom). Local row moments after
collapse and switching, also in the form needed for the valuation. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2]
variable (D : Data K 11 8) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
  (o : Fin 8) (η : Fin 11 → Fin 8 → Bool) (col : Collapse D o η)
include ho col

theorem allmom {n : ℕ} (J : Extract.Box K 7 n)
    (cross : ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
      Extract.val J (D.u i) (D.x p) (D.u j) (D.x q) = 0)
    (r t : ℕ)
    (caps : ∀ f g e h, J f g e h ≠ 0 → f.val+g.val ≤ 6 ∧ e.val+r ≤ 9 ∧ h.val+t ≤ 9)
    (α β : ℕ) (le : α+β ≤ 6) :
    ∑ i, lagrangeWeight D.x i ^ 2 * D.x i ^ (r+t) *
      EvenStage.response (switched (D.tournaments adj i) (η i)) D.u
        (fun u v => Extract.val J u (D.x i) v (D.x i)) α β = 0 := by
  rw [← corrected_weight D adj η _ cross]
  apply weighted_zero _ _ J r t caps α β le
  intro f e g h fg he hh
  have sw : EvenStage.flip (mono (K:=K) f e g h) = mono g h f e := by
    funext u s v y
    change v^f * y^e * u^g * s^h = _
    unfold mono; ring
  rw [corrected,LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,sw,
    cyclic_split D ho adj _ (path_root 0 o) fg he hh,
    collapse_mono D 0 o η col f e g h he fg (fun _ => hh),
    collapse_mono D 0 o η col g h f e hh (by omega) (fun _ => he),CharTwo.add_self_eq_zero]

theorem allmom_k (J : Extract.Box K 7 8) (s : Extract.Support 5 4 3 J)
    (cross : ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
      Extract.val J (D.u i) (D.x p) (D.u j) (D.x q) = 0)
    (k : Fin 11 → EvenStage.Tri K 8)
    (fac : ∀ a x y, Extract.val J x (D.x a) y (D.x a) = (x-y)^2 * EvenStage.Tri.value (k a) x y)
    (α β : ℕ) (le : α+β ≤ 6) :
    ∑ i, lagrangeWeight D.x i ^ 2 * test3 D.u (switched (D.tournaments adj i) (η i))
      (k i) α β = 0 := by
  have cap (f g e h) (nz : J f g e h ≠ 0) :
      f.val + g.val ≤ 6 ∧ e.val+0 ≤ 9 ∧ h.val+0 ≤ 9 := by
    have := (s f g e h nz).1
    unfold EvenStage.caps at this
    omega
  simpa only [test3,fac,Nat.add_zero,pow_zero,mul_one] using
    allmom D ho adj o η col J cross 0 0 cap α β le

#print axioms allmom
#print axioms allmom_k
end
end Harborth.BasePaper.Spoke.Cubic
