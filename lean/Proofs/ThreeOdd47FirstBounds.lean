import ThreeOdd47FirstShift

/-! R96 Lemma 8.1(b). The exceptional faces stay distinct. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b}

def totalX (S : System a b) (j : ℕ) := shift S.A j + shift S.B j
def totalC (S : System a b) (j : ℕ) := coeffs S.A j + coeffs S.B j
def totalY (S : System a b) (j : ℕ) := X 1 * shift S.A j + X 3 * shift S.B j
def totalD (S : System a b) (j : ℕ) := X 1 * coeffs S.A j + X 3 * coeffs S.B j

def faceA (a b j : ℕ) : Pred := fun x y s t =>
  x+j ≤ a ∧ y < b ∧ s < a ∧ t ≤ b ∧ (x+j < a ∨ (s+1=a ∧ t<b))
def faceB (a b j : ℕ) : Pred := fun x y s t =>
  y ≤ b ∧ x+j < a ∧ t < b ∧ s ≤ a ∧ (y < b ∨ (t+1=b ∧ s<a))

theorem nmem {P : Pred} {f : Poly a b} (n : ℕ) (h : f ∈ span a b P) :
    n • f ∈ span a b P := by
  induction n with
  | zero => rw [zero_nsmul]; exact Submodule.zero_mem _
  | succ n ih => rw [succ_nsmul]; exact Submodule.add_mem _ ih h

theorem coeffA_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    coeffs S.A j ∈ span a b (faceA a b j) := by
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (A_mem H l)
  unfold faceA shapeA; intros; omega

theorem coeffB_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    coeffs S.B j ∈ span a b (faceB a b j) := by
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (B_mem H l)
  unfold faceB shapeB; intros; omega

theorem Y_mem (H : Lift G S ∨ Central G S) {j : ℕ} (hj : 0 < j) :
    totalY S j ∈ span a b (fun x y s t => x+s+j < 2*a ∧ y+t ≤ 2*b ∧ x+t+j < a+b ∧
      y+s < a+b ∧ x+j ≤ a ∧ y ≤ b) := by
  have e : totalY S j = ∑ l ∈ Ico j (a+b+1),
      (l-1).choose (j-1) • (mono (l-j) l 0 0 * W S l) := by
    simp only [totalY,shift,if_neg hj.ne',mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm,mul_smul_comm,← nsmul_add]
    unfold W
    congr 1
    ring
  rw [e]
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (W_mem H l)
  rintro x y s t ⟨_,_,_,_,_,d,m⟩; omega

theorem X_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    totalX S j ∈ span a b (fun x y s t => x+s+j < 2*a ∧ y+t < 2*b) := by
  by_cases z : j=0
  · subst j
    rw [totalX,shift_zero,shift_zero,← System.r]
    exact span_mono (by unfold shape; intros; omega) (r_mem H 0)
  simp only [totalX,shift,if_neg z,← sum_add_distrib,← nsmul_add,← mul_add]
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (r_mem H l)
  unfold shape; intros; omega

theorem D_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    totalD S j ∈ span a b (fun x y s t => x+j ≤ a ∧ s ≤ a ∧ y ≤ b ∧ t ≤ b ∧
       (y < b ∨ t < b ∨ (x+j < a ∧ s < a))) := by
  unfold totalD
  rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  refine Submodule.add_mem _ (shift_mem (coeffA_mem H j) ?_) (shift_mem (coeffB_mem H j) ?_)
  · unfold faceA; intros; omega
  · unfold faceB; intros; omega

#print axioms Y_mem
#print axioms X_mem
#print axioms D_mem
end
end Harborth.ThreeOdd47.Slot.First
