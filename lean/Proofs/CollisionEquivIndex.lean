import CollisionSupportDefs
import EvenStageKeys

namespace Harborth.Collision
open MvPolynomial EvenStage
noncomputable section
variable {a d L : ℕ}

def quad (f e g h : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![f,e,g,h]
@[simp] lemma quad0 (f e g h : ℕ) : quad f e g h 0 = f := rfl
@[simp] lemma quad1 (f e g h : ℕ) : quad f e g h 1 = e := rfl
@[simp] lemma quad2 (f e g h : ℕ) : quad f e g h 2 = g := rfl
@[simp] lemma quad3 (f e g h : ℕ) : quad f e g h 3 = h := rfl

lemma quad_eta (m : Exp) : quad (m 0) (m 1) (m 2) (m 3) = m := by
  ext i
  fin_cases i <;> rfl

def reverseExp (m : Exp) : Exp := quad (m 2) (m 3) (m 0) (m 1)
def foldExp (m : Exp) : Exp := quad (m 0+m 2) (m 1+m 3) 0 0
def forward (m : Exp) := m 0 < m 2 ∨ m 0 = m 2 ∧ m 1 < m 3
def atomExp (t : Atom a d L) : Exp :=
  quad t.val.1.1.val t.val.1.2.val t.val.2.1.val t.val.2.2.val

@[simp] lemma reverse_reverse (m : Exp) : reverseExp (reverseExp m) = m := quad_eta m

lemma atom_inj : Function.Injective (atomExp (a:=a) (d:=d) (L:=L)) := by
  intro t u h
  apply Subtype.ext
  exact Prod.ext (Prod.ext (Fin.ext (congrArg (· 0) h)) (Fin.ext (congrArg (· 1) h)))
    (Prod.ext (Fin.ext (congrArg (· 2) h)) (Fin.ext (congrArg (· 3) h)))

lemma atom_forward (t : Atom a d L) : forward (atomExp t) := by
  have h := t.property.1
  simp only [atomExp,forward,quad0,quad1,quad2,quad3]
  omega

lemma atom_diff (t u : Atom a d L) : reverseExp (atomExp u) ≠ atomExp t := by
  intro e
  have h := atom_forward t
  rw [← e] at h
  have k := atom_forward u
  simp only [forward,reverseExp,quad0,quad1,quad2,quad3] at h k
  omega

lemma caps_reverse {m : Exp} (h : Caps a d L m) : Caps a d L (reverseExp m) := by
  simp only [Caps,reverseExp,quad0,quad1,quad2,quad3] at h ⊢
  omega

lemma caps_atom (t : Atom a d L) : Caps a d L (atomExp t) := by
  have h := t.property.2
  simp only [atomExp,Caps,quad0,quad1,quad2,quad3]
  unfold orig caps at h
  omega

lemma atom_of_caps (ha : 2 ≤ a) (hd : 2 ≤ d) (hL : 1 ≤ L) {m : Exp}
    (h : Caps a d L m) (f : forward m) : ∃ t : Atom a d L, atomExp t = m := by
  unfold Caps at h
  unfold forward at f
  refine ⟨⟨((⟨m 0,by omega⟩,⟨m 1,by omega⟩),(⟨m 2,by omega⟩,⟨m 3,by omega⟩)),?_⟩,quad_eta m⟩
  dsimp only
  unfold orig caps
  omega

#print axioms atom_of_caps
end
end Harborth.Collision
