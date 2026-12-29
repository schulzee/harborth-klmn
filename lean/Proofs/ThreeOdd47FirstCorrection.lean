import ThreeOdd47FirstEdge

/-! R96 (8.11). Both corner terms are represented by ordinary mask
products. Their lower faces have free targets and contribute zero. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

theorem coeffA_diff (H : Lift G S ∨ Central G S) (ha : 2 ≤ a)
    (r : ℕ) (m : f ∈ span a b (faceA a b j)) :
    diff G S.B r (X 1 * f) = M G (X 1 * coeffs S.B r * rev f) := by
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    by_cases h : x=a
    · exact diff_B_edge H r p h
    unfold faceA at p
    have d : X 1 * mono x y s t ∈ span a b (rectB (a-1) b (a-1) b) := by
      rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],mono_mul]
      exact mono_mem (by unfold rectB; omega)
    rw [diff_B_inner H _ d ha,rev_mono,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      mul_comm _ (coeffs S.B r),mul_assoc,mono_mul]
    symm
    have k : (mono (0+s) (1+t) (0+x) (0+y) : Poly a b) ∈
        span a b (fun _ _ s t => s<a ∧ t<b) := mono_mem (by omega)
    exact free_target G (span_mul (coeffB_mem H r) k (by unfold faceB; intros; omega))
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [mul_add,diff_add,i,l]; simp only [rev,map_add,mul_add]
  | smul _ _ _ i => rw [mul_smul_comm,diff_scale,i]; simp only [rev,map_smul,mul_smul_comm]

theorem coeffB_diff (H : Lift G S ∨ Central G S) (ha : 2 ≤ a)
    (r : ℕ) (m : f ∈ span a b (faceB a b j)) :
    diff G S.B r (X 3 * f) = M G (X 1 * coeffs S.B r * f) := by
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    by_cases h : s=a
    · exact diff_B_top H r p h
    unfold faceB at p
    have d : X 3 * mono x y s t ∈ span a b (rectB (a-1) b (a-1) b) := by
      rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono],mono_mul]
      exact mono_mem (by unfold rectB; omega)
    rw [diff_B_inner H _ d ha,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      mul_comm _ (coeffs S.B r),mul_assoc,mono_mul]
    symm
    have k : (mono (0+x) (1+y) (0+s) (0+t) : Poly a b) ∈
        span a b (fun _ _ s t => s<a ∧ t<b) := mono_mem (by omega)
    exact free_target G (span_mul (coeffB_mem H r) k (by unfold faceB; intros; omega))
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [mul_add,diff_add,i,l,mul_add,map_add]
  | smul _ _ _ i => rw [mul_smul_comm,diff_scale,i,mul_smul_comm,map_smul]

theorem D_permitted (H : Lift G S ∨ Central G S) (j : ℕ) :
    totalD S j ∈ span a b (permitted G S) := by
  by_cases L : Lift G S
  · exact span_mono (by
      intro x y s t p
      unfold permitted
      exact ⟨by omega,by omega,by omega,by omega,by intros; omega,fun h => (h L).elim⟩)
      (D_mem H j)
  have C := H.resolve_left L
  have z : coeffs S.B j = 0 := by simp [coeffs,C.dimB]
  rw [totalD,z,mul_zero,add_zero,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  have m : coeffs S.A j ∈ central a b := by
    apply Submodule.sum_mem
    intro l h
    have := (mem_Ico.mp h).1
    apply nmem
    apply shift_mem (C.dimA l)
    intros; omega
  apply shift_mem m
  unfold permitted; intros; omega

theorem diff_total (H : Lift G S ∨ Central G S) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (r : ℕ) (h : f ∈ span a b (permitted G S)) :
    M G (totalX S r * sym f) =
    test G S (r+1) (f + rev f) + diff G S.B r f := by
  have p := diff_A H ha hb h r
  rw [diff,CharTwo.add_eq_zero] at p
  unfold test totalX diff
  rw [add_mul,map_add,p,mul_add xi,add_mul,map_add,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]

theorem correction (H : Lift G S ∨ Central G S) (ha : 2 ≤ a) (hb : 2 ≤ b) (r i : ℕ) :
    M G (totalX S r * sym (totalD S i)) =
      test G S (r+1) (totalD S i) + test G S (r+1) (rev (totalD S i)) +
      (M G (X 1 * coeffs S.B r * rev (coeffs S.A i)) +
       M G (X 1 * coeffs S.B r * coeffs S.B i)) := by
  rw [diff_total H ha hb r (D_permitted H i)]
  have k : diff G S.B r (totalD S i) = _ :=
    (diff_add G S.B r _ _).trans (congrArg₂ (· + ·)
      (coeffA_diff H ha r (coeffA_mem H i)) (coeffB_diff H ha r (coeffB_mem H i)))
  rw [k,test,mul_add,map_add]; rfl

#print axioms correction
end
end Harborth.ThreeOdd47.Slot.First
