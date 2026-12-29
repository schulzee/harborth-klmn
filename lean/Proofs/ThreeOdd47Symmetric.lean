import ThreeOdd47Correct
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem rev_add (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add (rename flip) _ _
theorem rev_mul (f g : Poly a b) : rev (f*g) = rev f * rev g := map_mul (rename flip) _ _
theorem diag_add (f g : Poly a b) : diag (f+g) = diag f + diag g :=
  map_add (rename ![0,1,0,1]) _ _

theorem direct_sum (S : System a b) : S.direct + rev S.direct = S.J := by
  rw [System.direct,System.J,System.r,rev_add,rev_add,rev_rev]
  ac_rfl

theorem diag_J (S : System a b) : diag S.J = 0 := by
  rw [System.J,diag_add,diag_rev,CharTwo.add_self_eq_zero]

theorem symmetric_half (hs : Lift G S) (hr : rev S.direct = S.direct) (hd : diag S.direct = 0) :
    ∃ p ∈ central a b, S.direct = (correct S p).J := by
  have sym : rev (S.r 0) = S.r 0 := by
    apply CharTwo.add_eq_zero.mp
    rw [add_comm,← System.J,← direct_sum,hr,CharTwo.add_self_eq_zero]
  have cen : S.r 0 ∈ central a b := by
    have h : S.r 0 ∈ span a b (fun i j _ _ => i < a ∧ j < b) :=
      Submodule.add_mem _ (span_mono (fun _ _ _ _ e => ⟨e.1,e.2.1⟩) (boundA hs 0))
        (span_mono (fun _ _ _ _ e => ⟨e.1,e.2.1⟩) (boundB hs 0))
    have g : rev (S.r 0) ∈ span a b (fun _ _ i j => i < a ∧ j < b) :=
      span_rev h (by intros; assumption)
    rw [sym] at g
    exact span_mono (by intros; tauto) (span_both h g)
  rw [System.direct,diag_add,diag_rev,← diag_add] at hd
  obtain ⟨p,hp,eq⟩ := half_central cen sym hd
  refine ⟨p,hp,?_⟩
  rw [correct_J,← eq,← sym,System.r,rev_add,System.direct,
    add_assoc,← add_assoc (rev (S.A.r 0)),CharTwo.add_self_eq_zero,zero_add]

#print axioms symmetric_half
end
end Harborth.ThreeOdd47.Slot
