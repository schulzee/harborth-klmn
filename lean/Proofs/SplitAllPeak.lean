import SplitAll
import BundleAllStrips
import PoleCoefficientsMoments

/-! Card 129. The highest coefficient and its one-variable lift, on
either axis. No slot-difference condition enters the extraction. -/
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.EvenScalar Harborth.SplitAll
open OddTwo.Star OrderOne.Shift BundleAll Finset
noncomputable section
variable {K : Type} [Field K] {m n N M a b p : ℕ}
  {J : Array4 K m n} {h : I m} {D : Data K N M}

def face (J : Array4 K m n) (h : I m) (s y v : K) := grid (slice J h y) s v

lemma face_sum (s y v : K) : face J h s y v =
    ∑ k, ∑ l, ∑ j, J h j k l * y^j.val * s^k.val * v^l.val := by
  simp only [face,grid,series,BundleAll.slice,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def FaceCap (J : Array4 K m n) (h : I m) (a p b : ℕ) : Prop :=
  ∀ j k l, J h j k l ≠ 0 → k.val ≤ a ∧ j.val ≤ p ∧ l.val ≤ b

lemma box (cap : FaceCap J h a p b) : Box a p b (face J h) := by
  unfold face grid series BundleAll.slice
  simp only [series,sum_mul]
  apply Box.sum; intro k
  apply Box.sum; intro l
  apply Box.sum; intro j
  by_cases z : J h j k l = 0
  · simp only [z,zero_mul]; exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
  obtain ⟨hk,hj,hl⟩ := cap j k l z
  convert (Box.konst (J h j k l)).mul (Box.powers k.val j.val l.val)
    (by omega : 0+k.val ≤ a) (by omega : 0+j.val ≤ p) (by omega : 0+l.val ≤ b) using 1
  funext s y v
  ring

lemma represent (cap : FaceCap J h a p b) (y : K) :
    Rep a b (fun s v => face J h s y v) := by
  simp_rw [face_sum]
  apply Rep.sum; intro k
  apply Rep.sum; intro l
  apply Rep.sum; intro j
  by_cases z : J h j k l = 0
  · simp only [z,zero_mul]; exact Rep.zero
  exact Rep.mono _ _ _ (cap j k l z).1 (cap j k l z).2.2

lemma read [Infinite K] {r : ℕ} (P : I r → K) (zero : ∀ x, series P x = 0) (i : I r) :
    P i = 0 := by
  let x (i : I r) := Infinite.natEmbedding K i.val
  have hx : Function.Injective x := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  exact interpolate hx P (A:=r) (by intros; omega) univ (by simp) (fun j _ => zero _) i

lemma face_ne [Infinite K] (top : Peak J h) : face J h ≠ 0 := by
  intro e
  obtain ⟨j,k,l,ne⟩ := top.nz
  exact ne (read (fun j => J h j k l) (fun y =>
    read (slice J h y k) (fun v =>
      read (fun i => series (slice J h y i) v)
        (fun s => congrFun (congrFun (congrFun e s) y) v) k) l) j)

open Polynomial in
lemma lines (top : Peak J h) (cross : Crossing D J)
    {B : Fin N → Bool} {C₀ : Fin M → Bool}
    (split : ∀ u z i j, D.matrix u i z j = entry K B C₀ u z i j) :
    Lines h.val D.u D.x B C₀ (face J h) := by
  intro z i j ne
  let W := fun t => face J t (D.u i) (D.x z) (D.u j)
  refine ⟨∑ t, C (W t) * X^t.val,?_,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro t _
    by_cases le : t.val ≤ h.val
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];exact le)
    have zero (p k l) : J t p k l = 0 := by by_contra nz; exact le (top.top _ _ _ _ nz)
    simp [W,face_sum,zero]
  · simp [finsetSum_coeff,coeff_C_mul,coeff_X_pow,← Fin.ext_iff,W]
  intro u diff hit
  have bit : D.bit u i z j = true := by
    rw [← split,Data.matrix] at hit
    split at hit <;> simp_all
  simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,W,face,series] using
    (expand J (D.x u) (D.x z) (D.u i) (D.u j)).symm.trans (cross u i z j diff ne bit)

#print axioms lines
#print axioms face_ne
end
end Harborth.EvenStage.Cluster
