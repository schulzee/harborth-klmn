import SplitAllPrepare
import OddTwoReduction
import PoleCoefficientsMain
/-! The preparatory schedule on the original odd pole space.
No whole translation is needed when both axes pass their preparatory tests. -/
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll Finset
open Eight.Odd (keySum Ix ku)
noncomputable section
variable {K : Type} [Field K] {a d o L : ℕ}

lemma original_conditions (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (J : Coeff K a d (o+1)) (h : J ∈ (D.along (root r t)).space a d (o+1) 1) :
    Conditions D r t (o+1) (value (Original.expand J)) := by
  have e : value (Original.expand J) = eval J := by
    funext u s v y; exact Original.evaluated J _ _ _ _
  rw [e]
  refine ⟨h.1,?_⟩
  intro c hc f g k l hf hg hk hl
  rw [← h.2 c hc f g k l hf hg (by omega) (by omega)]
  simp only [keySum,Ix,Fintype.sum_prod_type,ku,Data.key,moment,Data.strip,
    Data.along,Data.replaceLift,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => by ring

variable (D : Data (Joint (2*a+1) (2*d)) (2*a+1) (2*d))
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ha : 2 ≤ a) (hd : 2 ≤ d) (pos : 0 < L) (la : L < a) (ld : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing (Joint (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P)
include hx hu ha hd pos la ld ho adj hp

theorem preparatory_zero (r : Fin (2*a+1)) (t : Fin (2*d))
    (rs : RowSteps D r L) (cs : ColSteps D t L) :
    (D.along P).space a d L 1 = ⊥ := by
  let := charP_genField_zmod2 ((2*a+1)+2*d)
  obtain ⟨o,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have paths : (D.along P).space a d (o+1) 1 = (D.along (root r t)).space a d (o+1) 1 :=
    Data.space_path 1 D ho hp (path_root r t)
  rw [paths]
  apply eq_bot_iff.mpr
  intro J mem
  apply PoleCoefficients.low_is_zero D hx hu ha hd ld ho adj (path_root r t) J mem
  have lim := preparatory la ld (original_conditions D r t J mem) (Original.expand_caps J) rs cs
  intro z nz
  rw [← Original.extractAtom J z] at nz
  refine ⟨lim _ _ _ _ nz,?_⟩
  rw [(Original.expanded_alt J).1] at nz
  exact lim _ _ _ _ nz

theorem split_zero {B : Fin (2*a+1) → Bool} {C : Fin (2*d) → Bool}
    (split : ∀ u z i j, D.matrix u i z j = entry _ B C u z i j) :
    (D.along P).space a d L 1 = ⊥ := by
  let := charP_genField_zmod2 ((2*a+1)+2*d)
  let := OddTwo.infinite_field a d
  let t : Fin (2*d) := ⟨0,by omega⟩
  apply preparatory_zero D hx hu ha hd pos la ld ho adj hp 0 t
  · intro u h h' h''
    exact split_pass D _ split (by omega) (by omega) (by omega)
  intro u h h' h''
  have rev (i j p q) : D.transpose.matrix i p j q = entry _ C B i j p q := by
    change D.matrix p i q j = _
    rw [split,entry,entry]
    ring
  intro m n J h₀
  exact split_pass (A:=a+u) (p:=d-u-1) (b:=a-u-2) (α:=d-1+u) D.transpose t rev (by omega) (by omega) (by omega)

#print axioms preparatory_zero
#print axioms split_zero
end
end Harborth.EvenStage.Cluster
