import BundleAllCaps
/-! #160, Theorem 6(a). Both translations move the whole member.
The bundle supplies every strip test. -/
namespace Harborth.EvenStage.BundleAll
open Harborth.PoleCoefficients (Odd)
open Harborth.Paper1 Harborth.Paper2 OrderOne.Shift
open Eight.Odd (keySum Ix ku)
noncomputable section
variable {K : Type} [Field K] {a d L o m n N : ℕ}

lemma conditions_of_mem (D : Data K (2*a+1) (2*d)) (b : Fin (2*a+1)) (c : Fin (2*d))
    {J : Coeff K a d (o+1)} (h : J ∈ (D.along (root b c)).space a d (o+1) 1) :
    Conditions D b c (o+1) (value (Original.expand J)) := by
  rw [show value (Original.expand J) = EvenStage.eval J from
    funext fun u => funext fun s => funext fun v => funext fun y => Original.evaluated J u v s y]
  refine ⟨h.1,?_⟩
  intro t ht r q k l hr hq hk hl
  refine Eq.trans ?_ (h.2 t ht r q k l hr hq (by omega) (by omega))
  simp only [keySum,Ix,Fintype.sum_prod_type,ku,Data.key,moment,Data.strip,
    Data.along,Data.replaceLift,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

variable (D : Odd a d) (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
include hx hu

lemma shift_cols (r : Fin (2*a+1)) (t : Fin (2*d)) (A : Array4 (Joint (2*a+1) (2*d)) m n)
    (ne : A ≠ 0) (alt : Alt4 A) (start : Conditions D r t L (value A)) :
    ∃ B : Array4 (Joint (2*a+1) (2*d)) m n, B ≠ 0 ∧ Alt4 B ∧
      (∀ i j k l, B i j k l ≠ 0 → Source A i j k l) ∧ Conditions D r t L (value B) := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  obtain ⟨φ,hx₁,hu₁⟩ := OrderOne.field_shift (2*a+1) (2*d) true
  apply translate_col D r t A ne alt start φ
  · intro i; rw [hx,hx₁]; simp [base,inc]
  · intro i; rw [hu,hu₁]; simp [base,inc]

lemma shift_rows (r : Fin (2*a+1)) (t : Fin (2*d)) (A : Array4 (Joint (2*a+1) (2*d)) m n)
    (ne : A ≠ 0) (alt : Alt4 A) (start : Conditions D r t L (value A)) :
    ∃ B : Array4 (Joint (2*a+1) (2*d)) m n, B ≠ 0 ∧ Alt4 B ∧
      (∀ i j k l, B i j k l ≠ 0 → Source (switch A) k l i j) ∧ Conditions D r t L (value B) := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  obtain ⟨ψ,hx₁,hu₁⟩ := OrderOne.field_shift (2*a+1) (2*d) false
  apply translate_row D r t A ne alt start ψ
  · intro i; rw [hx,hx₁]; simp [base,inc]
  · intro i; rw [hu,hu₁]; simp [base,inc]

theorem row_pole (ha : 3 ≤ a) (hd : 3 ≤ d) (pos : 0 < L) (la : L < a) (ld : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing (Joint (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P)
    (U : Bundle D N) (count : 3*a+min L (d-2) ≤ 2*N) (side : 2*d ≤ U.sides.size+2)
    (lc : min L (a-2) ≤ 4) : (D.along P).space a d L 1 = ⊥ := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  let r : Fin (2*a+1) := 0
  let t : Fin (2*d) := ⟨0,by omega⟩
  cases L with
  | zero => omega
  | succ o =>
    apply eq_bot_iff.mpr
    intro J h
    change J = 0
    by_contra nz
    have mem : J ∈ (D.along (root r t)).space a d (o+1) 1 := by
      rw [Data.along,Data.space_path 1 D ho (path_root r t) hp]
      exact h
    have ne : Original.expand J ≠ 0 := by
      intro z;apply nz; funext i;rw [← Original.extractAtom J i,z]; rfl
    obtain ⟨B,bn,ba,bs,bc⟩ := shift_cols D hx hu r t _ ne (Original.expanded_alt J)
      (conditions_of_mem D r t mem)
    have cap := first (a:=a) (d:=d) (L:=o+1) (Original.support J) bs
    obtain ⟨C,cn,ca,cs,cc⟩ := shift_rows D hx hu r t B bn ba bc
    have close := row_end U (bc.cross D r t) cap cs (cc.cross D r t) ca la (by omega) lc count side
    exact cn (row_terminal D hx hu (by omega) (by omega) ld ho adj r t C ca close cc)

#print axioms row_pole
end
end Harborth.EvenStage.BundleAll
