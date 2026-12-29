import TenAlign
import TenRecognize
import TenFits
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]
open Polynomial
set_option maxHeartbeats 1600000

lemma peak (Q : Box K[X] 5 4) (b : ℕ) :
    ∃ M, b+1 ≤ M ∧ (∀ i j l, (action Q i j 6 l).natDegree ≤ M) ∧
      (NoG (switch (extract (action Q) M)) → M = b+1) := by
  let f := fun p : I 5 × I 5 × I 6 => (action Q p.1 p.2.1 6 p.2.2).natDegree
  obtain ⟨⟨i,j,l⟩,_,mx⟩ := Finset.exists_max_image Finset.univ f (by simp)
  let h := (action Q i j 6 l).natDegree
  refine ⟨max (b+1) h,le_max_left _ _,fun p q r =>
    le_trans (mx (p,q,r) (Finset.mem_univ _)) (le_max_right _ _),?_⟩
  intro ng
  by_cases e : h ≤ b+1
  · exact max_eq_left e
  have z := ng 6 l i j rfl
  rw [max_eq_right (by omega)] at z
  have ne : action Q i j 6 l ≠ 0 := by
    intro eq
    simp [h,eq] at e
  exact False.elim ((leadingCoeff_ne_zero.mpr ne) z)

variable [CharP K 2] {D : Data K 9 10} {r : Row} {t : Col} {A P : Arr K}
lemma second_shift (cap : Column A) (pen : Pen A P)
    (fitA : Fits (D.along (root r t)) A) (fitP : Fits (D.along (root r t)) P)
    (ne : A ≠ 0) (φ : K →+* Fr K) (hx : ∀ i, φ (D.x i) = base (D.x i) + inc X)
    (hu : ∀ i, φ (D.u i) = base (D.u i)) :
    ∃ J : Arr K, J ≠ 0 ∧ Fits (D.along (root r t)) J ∧ Final J ∧
      (CaseI D r t J ∨ CaseII D r t J) := by
  obtain ⟨B,Q,c,nc,eqA,eqP⟩ := pair_clear φ (switch A) (switch P)
  obtain ⟨b,nz,bd⟩ := max_coeff (action_ne (eqA.ne nc (switch_ne ne)))
  let J := switch (extract (action B) b)
  have fit := fits_row fitA eqA hx hu b
  have fin : Final J := by
    intro i j k l hn
    exact (row_cap cap (eqA.origin bd (i:=k) (j:=l) (k:=i) (l:=j) hn)).2
  refine ⟨J,switch_ne nz,fit,fin,?_⟩

  rcases case_split fit fin fitA cap with first|⟨ng,_⟩
  · exact .inl first
  obtain ⟨M,hm,gp,maximal⟩ := peak Q b
  rcases recognizeII ng (fits_row fitP eqP hx hu M)
    (fun _ _ _ _ => narrow pen eqP gp) with first|⟨R,aux,edge,narrowR⟩
  · exact .inl first
  right
  refine ⟨ng,R,?_,aux⟩
  have he (g : Fin 3) :
      R 2 g = if M = b+1 then cubic J g else 0 := by
    rw [edge]
    exact aligned cap pen eqA eqP bd gp ⟨g.val,by omega⟩ hm
  have eq : M = b+1 := by
    by_contra hn
    exact hn (maximal (narrowR (funext fun g => (he g).trans (if_neg hn))))
  exact funext fun g => (he g).trans (if_pos eq)

theorem twice (fit : Fits (D.along (root r t)) A) (orig : Original A) (ne : A ≠ 0)
    (φ ψ : K →+* Fr K) (hx : ∀ i, φ (D.x i) = base (D.x i))
    (hu : ∀ i, φ (D.u i) = base (D.u i) + inc X)
    (hx' : ∀ i, ψ (D.x i) = base (D.x i) + inc X)
    (hu' : ∀ i, ψ (D.u i) = base (D.u i)) :
    ∃ J : Arr K, J ≠ 0 ∧ Fits (D.along (root r t)) J ∧ Final J ∧
      (CaseI D r t J ∨ CaseII D r t J) := by
  obtain ⟨B,_,c,nc,e,_⟩ := pair_clear φ A A
  obtain ⟨N,nz,bd⟩ := max_coeff (action_ne (e.ne nc ne))
  exact second_shift (fun _ _ _ _ hn => col_cap orig (e.origin bd hn))
    (penultimate orig e N bd) (fits_col fit e hx hu N) (fits_col fit e hx hu (N-1)) nz ψ hx' hu'

#print axioms twice

end
end Harborth.EvenStage.Ten

