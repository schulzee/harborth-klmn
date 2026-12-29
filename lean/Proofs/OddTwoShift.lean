import OddTwoShiftCaps
import EvenFieldShift

/-! §2 at order two. Two successive shifts transfer the original
crossings and all the odd-grid path tests to a nonzero leading member. -/
namespace Harborth.EvenStage.OddTwo
open OrderOne.Shift Polynomial Harborth.Paper2
open Eight.Odd (keySum keySum_orig keySum_quad pull_coeff sample Ix)
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))

def Conditions (F : Func K) :=
  (∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    F (D.u i) (D.x p) (D.u j) (D.x q) = 0) ∧
  ∀ c : ℕ, c ≤ 2 → ∀ p q k l : ℕ, p+c < d → q < d+c →
    k+c ≤ a → l ≤ a+c → keySum D r t F p q k l = 0

lemma transfer {F G : Func K} (cond : Conditions D r t F)
    (φ : K →+* Fr K) (x y : Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + x) (hu : ∀ i, φ (D.u i) = base (D.u i) + y)
    (P : Ix a d → K[X]) (N : ℕ) (scale : Fr K)
    (ev : ∀ i, sample D G i = (P i).coeff N)
    (he : ∀ i, inc (P i) = scale * φ (sample D F i)) :
    Conditions D r t G := by
  constructor
  · intro p i q j pn ij bit
    have e := he (p,i,q,j)
    simp only [sample,cond.1 p i q j pn ij bit,map_zero,mul_zero] at e
    have z : P (p,i,q,j) = 0 := inc_inj (e.trans (map_zero _).symm)
    exact (ev (p,i,q,j)).trans (by rw [z,coeff_zero])
  intro c hc p q k l hp hq hk hl
  exact pull_coeff D r t φ x y hx hu P N scale ev he p q k l
    (fun p' hp' q' hq' k' hk' l' hl' => cond.2 c hc _ _ _ _ (by omega)
      (by omega) (by omega) (by omega))

set_option maxHeartbeats 2000000
lemma both [CharP K 2] {J : Coeff K a d 2}
    (hJ : J ∈ (D.along (root r t)).space a d 2 1) (ne : J ≠ 0)
    (φ ψ : K →+* Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i))
    (hu : ∀ i, φ (D.u i) = base (D.u i) + inc X)
    (hx' : ∀ i, ψ (D.x i) = base (D.x i) + inc X)
    (hu' : ∀ i, ψ (D.u i) = base (D.u i)) :
    ∃ A : Arr K a d, A ≠ 0 ∧ OddTwo.Fits (D.along (root r t)) A := by
  obtain ⟨A,nz,alt,origA,ev⟩ := Eight.Original.encode J ne
  have start : Conditions D r t (eval A) := by
    rw [show eval A = EvenStage.eval J from funext fun _ => funext fun _ =>
      funext fun _ => funext fun _ => ev _ _ _ _]
    refine ⟨hJ.1,?_⟩
    intro c hc p q k l hp hq hk hl
    rw [keySum_orig]
    exact hJ.2 c hc p q k l hp hq (by omega) (by omega)
  obtain ⟨B,n,z,F,bnz,balt,src,be,bf⟩ := translate A nz alt φ
  have first : Conditions D r t (eval B) := by
    apply transfer D r t start φ 0 (inc X) (by simp [hx]) hu
      (fun i => F (D.u i.2.1) (D.u i.2.2.2) (D.x i.1) (D.x i.2.2.1)) n z
    · exact fun _ => be _ _ _ _
    · exact fun _ => bf _ _ _ _ (hu _) (hu _) (hx _) (hx _)
  have cap := fun i j k l h => col_hit origA (src i j k l h)
  obtain ⟨C,m,w,G,cnz,calt,src',ce,cf⟩ := translate (switch B) (switch_ne bnz) (switched _ balt) ψ
  have final : Conditions D r t (eval (switch C)) := by
    apply transfer D r t first ψ (inc X) 0 hx' (by simp [hu'])
      (fun i => G (D.x i.1) (D.x i.2.2.1) (D.u i.2.1) (D.u i.2.2.2)) m w
    · intro i
      simp only [sample,eval,switch_val,ce]
    · intro i
      rw [cf _ _ _ _ (hx' _) (hx' _) (hu' _) (hu' _),switch_val]
      rfl
  refine ⟨switch C,switch_ne cnz,?_,switched _ calt,final.1,?_⟩
  · intro i j k l h
    change C k l i j ≠ 0 at h
    have one := row_hit cap (src' k l i j h)
    rw [calt.1] at h
    exact ⟨one.1,one.2,(row_hit cap (src' l k j i h)).2⟩
  · intro c hc p q k l hp hq hk hl
    have eq := final.2 c hc p q k l hp hq hk hl
    rw [keySum_quad] at eq
    exact eq

theorem translation (D : Data (Joint (2*a+1) (2*d)) (2*a+1) (2*d))
    (hx : D.x = rows _ _) (hu : D.u = cols _ _) (r : Fin (2*a+1)) (t : Fin (2*d))
    {J : Coeff (Joint (2*a+1) (2*d)) a d 2}
    (hJ : J ∈ (D.along (root r t)).space a d 2 1) (ne : J ≠ 0) :
    ∃ A : Arr (Joint (2*a+1) (2*d)) a d, A ≠ 0 ∧ OddTwo.Fits (D.along (root r t)) A := by
  let := charP_genField_zmod2 ((2*a+1)+2*d)
  obtain ⟨φ,hx₁,hu₁⟩ := OrderOne.field_shift (2*a+1) (2*d) true
  obtain ⟨ψ,hx₂,hu₂⟩ := OrderOne.field_shift (2*a+1) (2*d) false
  apply both D r t hJ ne φ ψ
  · intro i; rw [hx,hx₁]; simp [base,inc]
  · intro i; rw [hu,hu₁]; simp [base,inc]
  · intro i; rw [hx,hx₂]; simp [base,inc]
  · intro i; rw [hu,hu₂]; simp [base,inc]

#print axioms translation
end
end Harborth.EvenStage.OddTwo
