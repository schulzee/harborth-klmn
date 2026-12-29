import ThreeOdd47SquareCol
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def source (a b : ℕ) := span a b fun x y _ _ => x < a ∧ y < b

theorem properties (hs : Lift G S ∨ Central G S) :
    S.direct ∈ directed a b ∧ S.A.r 0 ∈ source a b ∧ S.B.r 0 ∈ source a b := by
  rcases hs with h|h
  · exact ⟨bound_direct h,span_mono (fun _ _ _ _ u => ⟨u.1,u.2.1⟩) (boundA h 0),
      span_mono (fun _ _ _ _ u => ⟨u.1,u.2.1⟩) (boundB h 0)⟩
  rw [System.direct,nilB h,show rev (0 : Poly a b) = 0 by simp [rev],add_zero]
  refine ⟨span_mono ?_ (boundC h 0),span_mono (fun _ _ _ _ u => ⟨u.1,u.2.1⟩) (boundC h 0),
    Submodule.zero_mem _⟩
  unfold tailC; intros; omega

theorem rev_square_free {f c : Poly a b} (hf : f ∈ source a b)
    (hc : c ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t ≤ 1)) :
    M G (c * (rev f)^2) = 0 := by
  have r := span_rev (Q:=fun _ _ s t => s<a ∧ t<b) hf (by intros; assumption)
  rw [pow_two]
  apply free_target
  have z := span_mul (R:=fun _ _ s t => s+1 < 2*a ∧ t+1 < 2*b) r r (by intros; omega)
  exact span_mul hc z (by intros; omega)

theorem direct_sq (hs : Lift G S ∨ Central G S) :
    M G (xi * X 1 * S.direct^2 + xi * X 3 * rev (S.direct^2)) =
    M G (xi * X 1 * (S.A.r 0)^2 + xi * X 3 * (S.B.r 0)^2) := by
  obtain ⟨_,ha,hb⟩ := properties hs
  have f : M G (xi * X 1 * (rev (S.B.r 0))^2) = 0 :=
    rev_square_free hb (span_mono (by intros; omega) xiY_mem)
  have g : M G (xi * X 3 * (rev (S.A.r 0))^2) = 0 := by
    apply rev_square_free ha
    rw [show (xi * X 3 : Poly a b) = mono 1 0 0 1 + mono 0 0 1 1 by simp [xi,mono];ring]
    exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
  rw [System.direct,show ∀ t : Poly a b, rev (t^2) = (rev t)^2 from fun _ => map_pow (rename flip) _ _,
    rev_add,rev_rev,CharTwo.add_sq,CharTwo.add_sq,mul_add,mul_add (xi * X 3),
    map_add,map_add,map_add,f,g,zero_add,add_zero,map_add]

theorem start_direct (hs : Lift G S ∨ Central G S)
    (hz : ordered G S.direct = 0) (hd : diag S.direct = 0) : StartX G S := by
  apply First.start_of_square hs
  rw [← direct_sq hs]
  apply square_col
  · rw [pow_two]
    have u := (properties hs).1
    apply span_mul u u
    intros; omega
  · rw [pow_two]; exact ordered_mul G hz _
  · simp only [diag,map_pow] at *
    rw [hd]; simp
  · rw [← direct_sum,CharTwo.add_sq,show ∀ t : Poly a b, rev (t^2) = (rev t)^2 from
      fun _ => map_pow (rename flip) _ _]

#print axioms start_direct
end
end Harborth.ThreeOdd47.Slot
