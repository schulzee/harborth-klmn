import ThreeOdd47TransferBack

/-! R96 (8.15). All terms except the corner of the reflected coefficient
product have a free target. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def target (a b : ℕ) : Pred := fun _ _ s t => s<a ∧ t<b

theorem backA (H : Lift G S ∨ Central G S) (i : ℕ) :
    X 3 * rev (next S.A i) ∈ span a b (target a b) := by
  rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  apply shift_mem (P:=fun _ _ s t => s<a ∧ 1+t<b) _ (by unfold target; simp)
  apply next_mem (A_mem H)
  unfold shapeA; intros; omega

theorem backB (H : Lift G S ∨ Central G S) (i : ℕ) :
    X 1 * rev (next S.B i) ∈ span a b (fun _ _ s t => s+1<a ∧ t<b) := by
  rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  apply shift_mem (P:=fun _ _ s t => s+1<a ∧ t<b) _ (by simp)
  apply next_mem (B_mem H)
  unfold shapeB; intros; omega

theorem back_eq (H : Lift G S ∨ Central G S) (i : ℕ) :
    back S i = X 3 * rev (next S.A i) + X 1 * rev (next S.B i) := by
  rw [back,shift_next (stopA H),rev,map_mul,rename_X]; rfl

theorem shiftA_bound (H : Lift G S ∨ Central G S) (i : ℕ) :
    rev (shift S.A i) ∈ span a b (target a b) := by
  cases i with
  | zero =>
    rw [shift_zero]
    apply span_rev (P:=fun x y _ _ => x<a ∧ y<b) _ (by unfold target; simp)
    suffices ∀ j, S.A.r j ∈ span a b (fun x y _ _ => x<a ∧ y<b) from this 0
    intro j
    induction j using tail_ind S.A with
    | z j h => rw [h]; exact Submodule.zero_mem _
    | step j ih =>
      rw [S.A.recurs j,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
      exact Submodule.add_mem _ (span_mono (by unfold shapeA; intros; omega) (A_mem H j))
        (shift_mem ih (by intros; omega))
  | succ i =>
    rw [shift_next (stopA H),rev,map_mul,rename_X]
    exact backA H i

theorem corner_bound (H : Lift G S ∨ Central G S) (i : ℕ) :
    X 2 * back S i + rev (coeffs S.A i) ∈ span a b (target a b) := by
  have h : X 2 * back S i + rev (coeffs S.A i) =
      rev (shift S.A i) + (X 0 * X 1 * rev (next S.A i)) + X 2 * (X 1 * rev (next S.B i)) := by
    rw [back_eq H,step (stopA H) i]
    simp only [rev,theta,v,map_add,map_mul,rename_X,show flip 0=2 from rfl,show flip 1=3 from rfl,
      show flip 2=0 from rfl,show flip 3=1 from rfl]
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  rw [h,show (X 0 * X 1 : Poly a b) = mono 1 1 0 0 by simp [mono],
    show (X 2 : Poly a b) = mono 0 0 1 0 by simp [mono]]
  refine Submodule.add_mem _ (Submodule.add_mem _ (shiftA_bound H i) ?_)
    (shift_mem (backB H i) (by unfold target; intros; omega))
  apply shift_mem (P:=target a b) _ (by unfold target; simp)
  apply next_mem (A_mem H)
  unfold shapeA target; intros; omega

theorem back_corner (H : Lift G S ∨ Central G S) (r i : ℕ) :
    M G (xi * X 1 * totalC S r * back S i) =
      M G (X 1 * coeffs S.B r * rev (coeffs S.A i)) := by
  have h : back S i ∈ span a b (target a b) := by
    rw [back_eq H]
    exact Submodule.add_mem _ (backA H i)
      (span_mono (by unfold target; intros; omega) (backB H i))
  have m : xi * coeffs S.A r + X 0 * coeffs S.B r ∈
      span a b (fun _ _ s t => s ≤ a ∧ t ≤ b) := by
    rw [show (X 0 : Poly a b) = mono 1 0 0 0 by simp [mono]]
    exact Submodule.add_mem _ (span_mul xi_mem (coeffA_mem H r)
      (by unfold faceA; intros; omega)) (shift_mem (coeffB_mem H r)
        (by unfold faceB; intros; omega))
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  have e : xi * X 1 * totalC S r * back S i + X 1 * coeffs S.B r * rev (coeffs S.A i) =
      X 1 * ((xi * coeffs S.A r + X 0 * coeffs S.B r) * back S i +
        coeffs S.B r * (X 2 * back S i + rev (coeffs S.A i))) := by
    unfold totalC xi; ring
  rw [e,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  apply free_target
  apply shift_mem (P:=fun _ _ s t => s<2*a ∧ t<2*b) _ (by intros; omega)
  exact Submodule.add_mem _ (span_mul m h (by unfold target; intros; omega))
    (span_mul (coeffB_mem H r) (corner_bound H i) (by unfold faceB target; intros; omega))

#print axioms back_corner
end
end Harborth.ThreeOdd47.Slot.First

