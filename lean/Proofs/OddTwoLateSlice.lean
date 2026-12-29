import OddTwoLateLocal
import ResidueDoubleBasics

namespace Harborth.EvenStage.OddTwo.Late
open Harborth.Paper1 Harborth.Paper2 Finset Harborth.ResidueDouble Harborth.BasePaper.Spoke.Extract
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {B : Arr K a d}

lemma row_poly (hd : 3 ≤ d) (c : cap (i+1) B) (sy : sym B) (s : K) :
    ∃ Q : Tri K (2*d), Tri.Sym Q ∧ Tri.Bound Q ∧ ∀ u v, eval B u s v s = Tri.value Q u v := by
  let T : Tri K (d+2) := fun f g => ∑ e, ∑ h, B f g e h * s^e.val * s^h.val
  have st : Tri.Sym T := by
    intro f g
    unfold T
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [sy]; ring
  refine ⟨extendTri (2*d) T,ext_sym st,ext_bound ?_,?_⟩
  · intro f g ne
    obtain ⟨e,_,nz⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨h,_,nz⟩ := exists_ne_zero_of_sum_ne_zero nz
    have cp := c f g e h (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
    simp only [bounds,Cap,Side] at cp
    omega
  intro u v
  rw [ext_value (show d+2 ≤ 2*d by omega)]
  simp only [eval,OrderOne.Shift.val,Tri.value,T,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

lemma row_degree (c : cap (i+1) B) (u : K) : Deg (2*a) (fun s => eval B u s u s) := by
  unfold eval OrderOne.Shift.val
  apply Deg.sum; intro f; apply Deg.sum; intro g; apply Deg.sum; intro e; apply Deg.sum; intro h
  by_cases z : B f g e h = 0
  · exact ⟨0,by simp,by simp [z]⟩
  have cp := (c f g e h z).2.2.1.1
  refine ⟨Polynomial.C (B f g e h * u ^ f.val * u ^ g.val) *
    Polynomial.X ^ (e.val + h.val),(Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_pow]; omega),?_⟩
  intro s
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,pow_add]
  ring

private def ord (n : ℕ) : Tournament (Fin n) where
  adj p q := if p < q then 1 else 0
  irrefl _ := by simp
  complete p q ne := by
    rcases lt_or_gt_of_ne ne with t|t <;> simp [t,t.asymm]

lemma zero_coeff [CharP K 2] (D : Data K (2*a+1) (2*d)) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (sy : sym B) (z : ∀ u s, eval B u s u s = 0) : ∀ p k, B p p k k = 0 := by
  have hs : Symm (m:=d+2) (n:=a+2) B := sy
  have h₁ := D.hu.comp (Fin.castLE_injective (show d+2 ≤ 2*d by omega))
  have h₂ := D.hx.comp (Fin.castLE_injective (show a+2 ≤ 2*a+1 by omega))
  intro p k
  refine Tri.diagonal_coeff h₁ (f:=fun i j => B i j k k)
    (fun i j => hs i j k k) (ord _) ?_ p
  intro u
  change traceCol B u k k = 0
  refine Tri.diagonal_coeff h₂ (trace_sym hs u) (ord _) ?_ k
  intro s
  rw [trace_val,← z u s]
  simp only [Harborth.BasePaper.Spoke.Extract.val,eval,OrderOne.Shift.val]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

#print axioms zero_coeff
end
end Harborth.EvenStage.OddTwo.Late
