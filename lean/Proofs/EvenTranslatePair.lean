import EvenTranslateTests
import EvenTranslateOrig
import EvenTranslateTable
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

open Harborth.Two
variable [CharP K 2] {a d : ℕ}
  (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))

def tested (A : Array4 K d a) := Solves D b c (fun u s v y => val A u v s y)

lemma first_axis (A : Array4 K d a) (h : tested D b c A) (ne : A ≠ 0) (ha : Alt4 A)
    (φ : K →+* Fr K) (hx : ∀ i, φ (D.x i) = base (D.x i))
    (hu : ∀ i, φ (D.u i) = base (D.u i) + inc X) :
    ∃ B : Array4 K d a, B ≠ 0 ∧ Alt4 B ∧ tested D b c B ∧
      ∀ i j k l, B i j k l ≠ 0 → Source A i j k l := by
  obtain ⟨B,N,r,F,nz,alt,src,he,hf⟩ := translate A ne ha φ
  refine ⟨B,nz,alt,?_,src⟩
  unfold tested at *
  apply preserve h φ 0 (inc X) (by simp [hx]) hu
    (fun i => F (D.u i.2.1) (D.u i.2.2.2) (D.x i.1) (D.x i.2.2.1)) N r
  · exact fun _ => he _ _ _ _
  · exact fun _ => hf _ _ _ _ (hu _) (hu _) (hx _) (hx _)

lemma second_axis (B : Array4 K d a) (h : tested D b c B) (ne : B ≠ 0) (ha : Alt4 B)
    (φ : K →+* Fr K) (hx : ∀ i, φ (D.x i) = base (D.x i) + inc X)
    (hu : ∀ i, φ (D.u i) = base (D.u i)) :
    ∃ A : Array4 K d a, A ≠ 0 ∧ Alt4 A ∧ tested D b c A ∧
      ∀ i j k l, A i j k l ≠ 0 → Source (switch B) k l i j := by
  obtain ⟨A,N,r,F,nz,alt,src,he,hf⟩ := translate (switch B) (switch_ne ne) (switched B ha) φ
  refine ⟨switch A,switch_ne nz,switched _ alt,?_,fun i j k l => src k l i j⟩
  unfold tested at *
  apply preserve h φ (inc X) 0 hx (by simp [hu])
    (fun i => F (D.x i.1) (D.x i.2.2.1) (D.u i.2.1) (D.u i.2.2.2)) N r
  · intro i
    simp only [atIndex,switch_val,he]
  · intro i
    rw [hf _ _ _ _ (hx _) (hx _) (hu _) (hu _),switch_val]; rfl

lemma both (J : Coeff K a d 1) (hJ : J ∈ (D.along (root b c)).space a d 1 0) (ne : J ≠ 0)
    (φ ψ : K →+* Fr K) (hx : ∀ i, φ (D.x i) = base (D.x i))
    (hu : ∀ i, φ (D.u i) = base (D.u i) + inc X)
    (hx' : ∀ i, ψ (D.x i) = base (D.x i) + inc X)
    (hu' : ∀ i, ψ (D.u i) = base (D.u i)) :
    ∃ P : Table K d d, P ≠ 0 ∧ TranslatedMember D b c P := by
  obtain ⟨A,nA,hA,origA,eA⟩ := original J ne
  have t : tested D b c A := by
    unfold tested
    rw [show (fun u s v y => val A u v s y) = EvenStage.eval J from
      funext fun _ => funext fun _ => funext fun _ => funext fun _ => eA _ _ _ _]
    exact ⟨hJ.1,(initial_original D b c J).mpr hJ.2⟩
  obtain ⟨B,nB,hB,tB,sB⟩ := first_axis D b c A t nA hA φ hx hu
  obtain ⟨U,nU,hU,tU,sU⟩ := second_axis D b c B tB nB hB ψ hx' hu'
  have capB i j k l (nz : B i j k l ≠ 0) := cap_one origA (sB i j k l nz)
  have capU i j k l (nz : U i j k l ≠ 0) := cap_two capB (sU i j k l nz)
  obtain ⟨P,nP,hP,aP,eP⟩ := table U nU hU (fun i j k l nz =>
    translated_caps_reverse (capU i j k l nz) (capU j i l k (by rw [← hU.1]; exact nz)))
  refine ⟨P,nP,hP,aP,?_⟩
  rw [show W P = (fun u s v y => val U u v s y) from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => eP _ _ _ _]
  exact tU
#print axioms both
end
end Harborth.EvenStage.OrderOne.Shift
