import EvenScalarDivision
namespace Harborth.EvenScalar.Grid
variable {K : Type} [Field K] {a d i : ℕ} {J L : Coeff K}

theorem Divide.up (div : Divide J L) {f e g h : ℕ} (z : L f e g h ≠ 0) :
    ∃ r t, J f r g t ≠ 0 ∧ e < r ∧ r+t = e+h+1 := by
  induction h generalizing e with
  | zero =>
    refine ⟨e+1,0,?_,by omega,by omega⟩
    simpa [div f (e+1) g 0] using z
  | succ h ih =>
    by_cases live : J f (e+1) g (h+1) ≠ 0
    · exact ⟨e+1,h+1,live,by omega,by omega⟩
    have child : L f (e+1) g h ≠ 0 := by
      intro n
      apply live
      simpa [div f (e+1) g (h+1),n] using z
    obtain ⟨r,t,w,b,c⟩ := ih child
    exact ⟨r,t,w,by omega,by omega⟩

theorem Divide.down (div : Divide J L) {f e g h : ℕ} (z : L f e g h ≠ 0) :
    ∃ r t, J f r g t ≠ 0 ∧ h < t ∧ r+t = e+h+1 := by
  have flip : Divide (fun f e g h => J f h g e) (fun f e g h => L f h g e) := by
    intro f e g h
    dsimp only
    rw [div,add_comm]
  obtain ⟨t,r,w,b,c⟩ := flip.up (e := h) (h := e) (f := f) (g := g) z
  exact ⟨r,t,w,b,by omega⟩

theorem Divide.caps (div : Divide J L) (s : StageCaps a d i J) :
    StageCaps a d (i+1) L := by
  intro f e g h nz
  obtain ⟨r,t,w,b,c⟩ := div.up nz
  obtain ⟨u,v,y,l,m⟩ := div.down nz
  have one := s _ _ _ _ w
  have two := s _ _ _ _ y
  omega

#print axioms Divide.caps
end Harborth.EvenScalar.Grid
