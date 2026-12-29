import ThreeOdd47TransferProject

/-! R96 §10, steps 2 and 3. Bounds for the two remainders. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}

def shape (a b i : ℕ) : Pred := fun x y s t =>
  x+i ≤ a ∧ y+i ≤ b ∧ x<a ∧ y<b ∧ x+s+i < 2*a ∧ y+t+i < 2*b
def trim (a b i : ℕ) : Pred := fun x y s t =>
  x+i ≤ a ∧ y+i ≤ b ∧ s < a ∧ t < b

def e (S : System a b) (i : ℕ) := S.A.e i + S.B.e i

theorem recurs (S : System a b) (i : ℕ) : S.r i = e S i + v * S.r (i+1) := by
  unfold System.r e
  rw [S.A.recurs i,S.B.recurs i,mul_add,add_add_add_comm]

theorem finite (S : System a b) : ∃ n, ∀ i ≥ n, S.r i = 0 := by
  obtain ⟨n,u⟩ := S.A.finite
  obtain ⟨m,w⟩ := S.B.finite
  exact ⟨max n m,fun i h => by rw [System.r,u i (by omega),w i (by omega),add_zero]⟩

theorem backwards (S : System a b) (C : ℕ → Prop) (z : ∀ i, S.r i = 0 → C i)
    (step : ∀ i, C (i+1) → C i) (i : ℕ) : C i := by
  obtain ⟨n,h⟩ := finite S
  suffices ∀ j i, n ≤ i+j → C i from this n i (by omega)
  intro j
  induction j with
  | zero => exact fun i hi => z i (h i (by omega))
  | succ j ih => exact fun i hi => step i (ih (i+1) (by omega))

variable (H : Lift G S ∨ Central G S)
include H
theorem e_mem (i : ℕ) :
    e S i ∈ span a b (fun x y s t => shape a b i x y s t ∧ s ≤ a ∧ t ≤ b) := by
  unfold e
  rcases H with h|h
  · apply Submodule.add_mem
    · exact span_mono (P:=shapeA a b i) (by unfold shapeA shape; intros; omega) (h.dimA i)
    · exact span_mono (P:=shapeB a b i) (by unfold shapeB shape; intros; omega) (h.dimB i)
  · rw [h.dimB,add_zero]
    apply span_mono _ (h.dimA i)
    unfold shape; intros; omega

theorem r_mem (i : ℕ) : S.r i ∈ span a b (shape a b i) := by
  induction i using backwards S with
  | z i hz => rw [hz]; exact Submodule.zero_mem _
  | step i ih =>
    rw [recurs S i]
    refine Submodule.add_mem _ (span_mono (fun _ _ _ _ h => h.1) (e_mem H i)) ?_
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    apply span_map (LinearMap.mul (K a b) _ (mono 0 0 1 1)) ih
    intro x y s t h
    change mono 0 0 1 1 * mono x y s t ∈ _
    rw [mono_mul]
    apply mono_mem
    unfold shape at *; omega

theorem deg_px (hx : xi ∣ S.J) (i : ℕ) : degreeOf 3 (px 0 (S.r i)) ≤ b-1 := by
  induction i with
  | zero =>
    obtain ⟨g,hg⟩ := hx
    have k := congrArg (px 0) hg
    rw [System.J,map_add,px_xi,CharTwo.add_eq_zero] at k
    rw [k]
    have u : px 0 (rev (S.r 0)) ∈ span a b (fun _ _ _ t => t<b) := by
      apply span_map ((px 0).comp (rename flip).toLinearMap) (r_mem H 0)
      intro x y s t h
      change px 0 (rev (mono x y s t)) ∈ _
      rw [rev_mono,px,onMono_apply]
      exact mono_mem h.2.2.2.1
    exact degreeOf_le_iff.mpr fun m hm => Nat.le_sub_one_of_lt (span_iff.mp u m hm)
  | succ i ih =>
    by_cases z : px 0 (S.r (i+1)) = 0
    · simp [z]
    have k : px 0 (e S i) ∈ span a b (fun _ _ _ t => t ≤ b) := by
      apply span_map (px 0) (e_mem H i)
      intro x y s t h
      rw [px,onMono_apply]; exact mono_mem h.2.2
    have l : degreeOf 3 (px 0 (S.r i) + px 0 (e S i)) ≤ b :=
      (degreeOf_add_le _ _ _).trans (max_le (by omega) (degreeOf_le_iff.mpr (span_iff.mp k)))
    rw [recurs S i,map_add,add_right_comm,CharTwo.add_self_eq_zero,zero_add,px_v,
      degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) z,
      mul_comm (X 0),degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self] at l
    omega

theorem deg_py (hy : eta ∣ S.J) (i : ℕ) : degreeOf 2 (py 0 (S.r i)) ≤ a-1 := by
  induction i with
  | zero =>
    obtain ⟨g,hg⟩ := hy
    have k := congrArg (py 0) hg
    rw [System.J,map_add,py_eta,CharTwo.add_eq_zero] at k
    rw [k]
    have u : py 0 (rev (S.r 0)) ∈ span a b (fun _ _ s _ => s<a) := by
      apply span_map ((py 0).comp (rename flip).toLinearMap) (r_mem H 0)
      intro x y s t h
      change py 0 (rev (mono x y s t)) ∈ _
      rw [rev_mono,py,onMono_apply]
      exact mono_mem h.2.2.1
    exact degreeOf_le_iff.mpr fun m hm => Nat.le_sub_one_of_lt (span_iff.mp u m hm)
  | succ i ih =>
    by_cases z : py 0 (S.r (i+1)) = 0
    · simp [z]
    have k : py 0 (e S i) ∈ span a b (fun _ _ s _ => s ≤ a) := by
      apply span_map (py 0) (e_mem H i)
      intro x y s t h
      rw [py,onMono_apply]; exact mono_mem h.2.1
    have l : degreeOf 2 (py 0 (S.r i) + py 0 (e S i)) ≤ a :=
      (degreeOf_add_le _ _ _).trans (max_le (by omega) (degreeOf_le_iff.mpr (span_iff.mp k)))
    rw [recurs S i,map_add,add_right_comm,CharTwo.add_self_eq_zero,zero_add,py_v,
      degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) z,
      degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self] at l
    omega

#print axioms deg_px
#print axioms deg_py
end
end Harborth.ThreeOdd47.Slot.Transfer
