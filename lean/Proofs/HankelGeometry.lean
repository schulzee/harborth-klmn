import OrderFreeAxis
import BipUpper

/-! Realization of the signed axis pattern. Collinear vertices in the
same part are harmless. The final perturbation preserves each tested
sign and excludes triple intersections. -/
namespace Harborth.OrderFree
open Harborth.Upper
noncomputable section
variable {N M : ℕ} (A : Axis N) (P : Axis M)
namespace Axis

def coord (i : Fin N) : ℝ := if i ∈ A.side then -((i.val:ℝ)+1) else i.val+1

lemma nz (i : Fin N) : A.coord i ≠ 0 := by
  unfold coord
  split <;> have h : 0 < (i.val:ℝ) + 1 := by positivity
  all_goals linarith

lemma inj : Function.Injective A.coord := by
  intro i j h
  have a : |A.coord i| = (i.val:ℝ) + 1 := by
    unfold coord
    split <;> simp only [abs_neg,abs_of_pos (by positivity : 0 < (i.val:ℝ) + 1)]
  have b : |A.coord j| = (j.val:ℝ) + 1 := by
    unfold coord
    split <;> simp only [abs_neg,abs_of_pos (by positivity : 0 < (j.val:ℝ) + 1)]
  rw [h,b] at a
  exact Fin.ext (by exact_mod_cast (add_right_cancel a.symm))

lemma closer (i j : Fin N) :
    A.coord i * (A.coord i - A.coord j) < 0 ↔ A.near i j := by
  have a : 0 < (i.val:ℝ) + 1 := by positivity
  have b : 0 < (j.val:ℝ) + 1 := by positivity
  have h : (i.val:ℝ) < j.val ↔ i < j := by exact_mod_cast Iff.rfl
  by_cases u : i ∈ A.side <;> by_cases v : j ∈ A.side <;>
    simp only [coord,near,same,u,v,if_true,if_false,mul_neg_iff,←h] <;> constructor <;>
    intro k <;> first | tauto | grind

lemma far (i j : Fin N) (h : A.near j i) :
    0 < A.coord i * (A.coord i - A.coord j) := by
  refine lt_of_le_of_ne (not_lt.mp (mt (A.closer i j).mp (fun u => h.2.not_gt u.2))) ?_
  exact (mul_ne_zero (A.nz i) (sub_ne_zero.mpr (A.inj.ne h.2.ne'))).symm
end Axis

def placement : Place 0 N M
  | .inl i => Fin.elim0 i
  | .inr (.inl i) => (A.coord i,0)
  | .inr (.inr j) => (0,P.coord j)

lemma first_det (x y u : ℝ) : det (x,0) (0,y) (u,0) = y*(x-u) := by
  unfold det; ring

lemma second_det (x y v : ℝ) : det (x,0) (0,y) (0,v) = x*(y-v) := by
  unfold det; ring

lemma flip (p q r : Point) (h : det p q r ≠ 0) : det q p r ≠ 0 := by
  rw [show det q p r = -det p q r by unfold det; ring]
  exact neg_ne_zero.mpr h

lemma valid : Valid (placement A P) := by
  constructor
  · rintro (x|i|j) (y|k|l) <;> first | exact Fin.elim0 x | exact Fin.elim0 y |
      simp [placement,A.inj.eq_iff,P.inj.eq_iff,A.nz,P.nz,Ne.symm (A.nz _),Ne.symm (P.nz _)]
  · rintro (x|i|j) (y|k|l) (z|u|v) <;> first | exact Fin.elim0 x | exact Fin.elim0 y | exact Fin.elim0 z | simp [placement,color]
    all_goals intros
    all_goals first | rw [first_det] | rw [second_det] | (apply flip; rw [first_det]) | (apply flip; rw [second_det])
    all_goals simp [A.nz,P.nz,sub_ne_zero,A.inj.eq_iff,P.inj.eq_iff]; grind

lemma axis_cross (i k : Fin N) (j l : Fin M) :
    Upper.Cross (A.coord i,0) (0,P.coord j) (A.coord k,0) (0,P.coord l) ↔
      Cross A P (i,j) (k,l) := by
  unfold Upper.Cross Cross
  simp only [first_det,second_det]
  rw [show P.coord l * (A.coord k - A.coord i) * (A.coord k * (P.coord l - P.coord j)) =
      A.coord k * (A.coord k - A.coord i) * (P.coord l * (P.coord l - P.coord j)) by ring,
    show P.coord j * (A.coord i - A.coord k) * (A.coord i * (P.coord j - P.coord l)) =
      A.coord i * (A.coord i - A.coord k) * (P.coord j * (P.coord j - P.coord l)) by ring]
  constructor
  · rintro ⟨a,b⟩
    rcases mul_neg_iff.mp a with ⟨_,x⟩|⟨x,_⟩ <;> rcases mul_neg_iff.mp b with ⟨_,y⟩|⟨y,_⟩
    · exact False.elim (((P.closer _ _).mp x).2.not_gt ((P.closer _ _).mp y).2)
    · exact .inl ⟨(A.closer _ _).mp y,(P.closer _ _).mp x⟩
    · exact .inr ⟨(A.closer _ _).mp x,(P.closer _ _).mp y⟩
    · exact False.elim (((A.closer _ _).mp x).2.not_gt ((A.closer _ _).mp y).2)
  · rintro (⟨x,y⟩|⟨x,y⟩)
    · exact ⟨mul_neg_of_pos_of_neg (A.far _ _ x) ((P.closer _ _).mpr y),
        mul_neg_of_neg_of_pos ((A.closer _ _).mpr x) (P.far _ _ y)⟩
    · exact ⟨mul_neg_of_neg_of_pos ((A.closer _ _).mpr x) (P.far _ _ y),
        mul_neg_of_pos_of_neg (A.far _ _ x) ((P.closer _ _).mpr y)⟩

theorem axis_drawing :
    ∃ D : Bip.Drawing N M, ∀ e f : Grid N M, Bip.meet D e f ↔ Cross A P e f := by
  obtain ⟨U,hs,hu,hx⟩ := mem_nhds_iff.mp (stable_near (valid A P))
  obtain ⟨ho,hd⟩ := distinct_abscissae 0 N M
  obtain ⟨g,⟨hg,hi⟩,hgen⟩ := (dense_general 0 N M).inter_open_nonempty _ (hu.inter ho)
    (hd.inter_open_nonempty _ hu ⟨placement A P,hx⟩)
  obtain ⟨inj,st⟩ := hs hg
  have vg := valid_of_stable inj st
  refine ⟨Bip.affineDrawing vg hgen hi,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_cases ind : Bip.Indep (i,j) (k,l)
  · refine (and_iff_right ind).trans ((Bip.affine_cross vg ind).trans ?_)
    rw [← axis_cross]
    have eq := bit_eq st (.inr (.inl i)) (.inr (.inr j)) (.inr (.inl k)) (.inr (.inr l))
      (by simp [color]) (by simp [color]) (by simpa using ind.1) (by simp) (by simp) (by simpa using ind.2)
    have aux (p q r s) : Upper.Cross p q r s ↔ bit p q r s = 1 := by
      by_cases h : Upper.Cross p q r s <;> simp [bit,h]
    rw [aux,aux]
    exact iff_of_eq (congrArg (fun x => x = 1) eq.symm)
  · have h : ¬ Cross A P (i,j) (k,l) := by
      rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ind ⟨a.2.ne,b.2.ne'⟩
      · exact ind ⟨a.2.ne',b.2.ne⟩
    exact iff_of_false (fun h => ind h.1) h

#print axioms axis_drawing
end
end Harborth.OrderFree
