import BundleAllOriginal
import EightTests
import PoleCoefficientsMain
import EvenFieldShift

/-! Generalization of OddTwoShift to all orders. Two successive shifts transfer the original
crossings and all the odd-grid path tests to a nonzero leading member. -/
namespace Harborth.EvenStage.BundleAll
open OrderOne.Shift Polynomial Harborth.Paper2
open Eight.Odd (keySum keySum_orig keySum_quad pull_coeff sample Ix)
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))

def value {m n : ℕ} (A : Array4 K m n) : Func K := fun u s v y => val A u v s y

def Conditions (L : ℕ) (F : Func K) :=
  (∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    F (D.u i) (D.x p) (D.u j) (D.x q) = 0) ∧
  ∀ c : ℕ, c ≤ L → ∀ p q k l : ℕ, p+c < d → q < d+c →
    k+c ≤ a → l ≤ a+c → keySum D r t F p q k l = 0

lemma transfer {L : ℕ} {F G : Func K} (cond : Conditions D r t L F)
    (φ : K →+* Fr K) (x y : Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + x) (hu : ∀ i, φ (D.u i) = base (D.u i) + y)
    (P : Ix a d → K[X]) (N : ℕ) (scale : Fr K)
    (ev : ∀ i, sample D G i = (P i).coeff N)
    (he : ∀ i, inc (P i) = scale * φ (sample D F i)) :
    Conditions D r t L G := by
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

variable {m n L : ℕ}

theorem translate_col [CharP K 2] (A : Array4 K m n) (ne : A ≠ 0) (alt : Alt4 A)
    (start : Conditions D r t L (value A)) (φ : K →+* Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i))
    (hu : ∀ i, φ (D.u i) = base (D.u i) + inc X) :
    ∃ B : Array4 K m n, B ≠ 0 ∧ Alt4 B ∧ (∀ i j k l, B i j k l ≠ 0 → Source A i j k l) ∧
      Conditions D r t L (value B) := by
  obtain ⟨B,n,z,F,bnz,balt,src,be,bf⟩ := translate A ne alt φ
  refine ⟨B,bnz,balt,src,?_⟩
  apply transfer D r t start φ 0 (inc X) (by simp [hx]) hu
    (fun i => F (D.u i.2.1) (D.u i.2.2.2) (D.x i.1) (D.x i.2.2.1)) n z
  · exact fun _ => be _ _ _ _
  · exact fun _ => bf _ _ _ _ (hu _) (hu _) (hx _) (hx _)

theorem translate_row [CharP K 2] (A : Array4 K m n) (ne : A ≠ 0) (alt : Alt4 A)
    (start : Conditions D r t L (value A)) (ψ : K →+* Fr K)
    (hx' : ∀ i, ψ (D.x i) = base (D.x i) + inc X)
    (hu' : ∀ i, ψ (D.u i) = base (D.u i)) :
    ∃ B : Array4 K m n, B ≠ 0 ∧ Alt4 B ∧ (∀ i j k l, B i j k l ≠ 0 → Source (switch A) k l i j) ∧
      Conditions D r t L (value B) := by
  obtain ⟨C,m,w,G,cnz,calt,src,ce,cf⟩ := translate (switch A) (switch_ne ne) (switched _ alt) ψ
  refine ⟨switch C,switch_ne cnz,switched _ calt,fun i j k l h => src k l i j h,?_⟩
  apply transfer D r t start ψ (inc X) 0 hx' (by simp [hu'])
    (fun i => G (D.x i.1) (D.x i.2.2.1) (D.u i.2.1) (D.u i.2.2.2)) m w
  · intro i
    simp only [sample,value,switch_val,ce]
  · intro i
    rw [cf _ _ _ _ (hx' _) (hx' _) (hu' _) (hu' _),switch_val]
    rfl
theorem Conditions.cross {A : Array4 K m n} (cp : Conditions D r t L (value A)) :
    Crossing D (switch A) := by
  intro p i q j hp hi h
  rw [switch_val]
  exact cp.1 _ _ _ _ hp hi h

theorem Conditions.tiers [CharP K 2] {W : Func K} (cp : Conditions D r t L W) :
    Harborth.PoleCoefficients.Tiers (D.along (root r t)) L W := by
  intro c hc p q k l hp hq hk hl
  have e := cp.2 c hc p q k l hp hq hk hl
  rw [keySum_quad] at e
  refine Eq.trans ?_ e
  simp only [Harborth.PoleCoefficients.raw,LinearMap.comp_apply,LinearMap.mul_apply']
  change D.quad (lift D.matrix (root r t)) _ = _
  congr 1
  funext u s v y
  simp only [Pi.mul_apply,mono,CharTwo.sub_eq_add]
  ring

#print axioms translate_row
#print axioms translate_col
#print axioms Conditions.tiers
end
end Harborth.EvenStage.BundleAll
