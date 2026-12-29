import CubicAllmomForm
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1200000

lemma weighted_zero (A : Func K →ₗ[K] K)
    (van : ∀ f e g h : ℕ, f+g ≤ 13 → e ≤ 9 → h ≤ 9 → A (mono f e g h) = 0)
    {n : ℕ} (J : Extract.Box K 7 n) (r t : ℕ)
    (caps : ∀ f g e h, J f g e h ≠ 0 → f.val+g.val ≤ 6 ∧ e.val+r ≤ 9 ∧ h.val+t ≤ 9)
    (α β : ℕ) (le : α+β ≤ 6) : A (weighted (Extract.val J) r t α β) = 0 := by
  have eq : weighted (Extract.val J) r t α β =
      ∑ f, ∑ g, ∑ e, ∑ h, J f g e h •
        (mono (f.val+α+1) (e.val+r) (g.val+β) (h.val+t) -
         mono (f.val+α) (e.val+r) (g.val+β+1) (h.val+t)) := by
    funext u s v y
    simp only [weighted,Extract.val,mul_sum,sum_mul,Finset.sum_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,mono,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [eq]
  simp only [map_sum,map_smul,map_sub]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  by_cases z : J f g e h = 0
  · rw [z,zero_smul]
  obtain ⟨fg,he,hh⟩ := caps f g e h z
  rw [van _ _ _ _ (by omega) he hh,van _ _ _ _ (by omega) he hh,sub_zero,smul_zero]

lemma cyclic_split (D : Data K 11 8) (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (P : Pairing K 11 8) (hp : Path P)
    {f e g h : ℕ} (fg : f+g ≤ 13) (he : e ≤ 9) (hh : h ≤ 9) :
    D.quad D.matrix (mono f e g h) =
      D.quad (EvenStage.lift D.matrix P) (mono f e g h) +
      D.quad (EvenStage.lift D.matrix P) (mono g h f e) := by
  simp only [Data.quad_mono,Data.prodTest]
  rcases show f+2 ≤ 8 ∨ g+2 ≤ 8 by omega with u|u
  · have c := mon_cyclic D.hx D.hu u (by omega : e+2 ≤ 11)
    rw [lift_left hp _ _ c,zero_add,lift_right ho hp _ _ c,flip_cycle adj _ _ c]
  have c := mon_cyclic D.hx D.hu u (by omega : h+2 ≤ 11)
  rw [lift_right ho hp _ _ c,lift_left hp _ _ c,add_zero]

#print axioms weighted_zero
#print axioms cyclic_split
end
end Harborth.BasePaper.Spoke.Cubic
