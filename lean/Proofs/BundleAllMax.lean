import BundleAllStep

/-! Card 160. A nonzero highest strip imposes a strict inequality
on the opposite degree. For two bundles these inequalities contradict
each other, even below both central strips. -/
namespace Harborth.EvenStage.BundleAll
open Finset OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {m n r s N M a d T C A : ℕ}

structure Peak (J : Array4 K m n) (h : I m) : Prop where
  top : ∀ i j k l, J i j k l ≠ 0 → i.val ≤ h.val
  nz : ∃ j k l, J h j k l ≠ 0

lemma peak {J : Array4 K m n} (nz : J ≠ 0) : ∃ h, Peak J h := by
  classical
  let S := univ.filter fun i => ∃ j k l, J i j k l ≠ 0
  have hn : S.Nonempty := by
    by_contra h
    apply nz
    funext i j k l
    by_contra t
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,j,k,l,t⟩⟩
  obtain ⟨i,hi,up⟩ := S.exists_max_image Fin.val hn
  exact ⟨i,fun w j k l ne => up w (mem_filter.mpr ⟨mem_univ _,j,k,l,ne⟩),(mem_filter.mp hi).2⟩

def Bound (a d T : ℕ) (J : Array4 K m n) : Prop :=
  ∀ i j k l, J i j k l ≠ 0 → i.val+1 ≤ a+T ∧ j.val+1 ≤ a+T ∧
    i.val+j.val+2 ≤ 2*a ∧ i.val+l.val+3 ≤ a+d

lemma obstruction {D : Data K r s} (U : Bundle D N) {J : Array4 K m n}
    (cross : Crossing D J) (bd : Bound a d T J)
    (lim : T ≤ a) (count : 3*a+T ≤ 2*N)
    {h : I m} (p : Peak J h) (cap : ∀ j k l, J h j k l ≠ 0 → k.val ≤ A) :
    U.sides.size + h.val < A+a+d := by
  obtain ⟨j,k,l,z⟩ := p.nz
  have bounds := bd _ _ _ _ z
  by_contra! ge
  apply z
  apply step U J cross h p.top (A:=A) (B:=a+d-3-h.val)
    (G:=min (a+T-1) (2*a-2-h.val)) _ _ _ _ j k l
  · intro w b c ne
    have := bd _ _ _ _ ne
    exact ⟨cap w b c ne,by omega,by omega⟩
  all_goals omega

theorem both {D : Data K r s} (U : Bundle D N) (V : Bundle D.transpose M)
    {J : Array4 K m n} (cross : Crossing D J)
    (row : Bound a d T J) (col : Bound d a C (switch J))
    (ta : T ≤ a) (cd : C ≤ d) (rows : 3*a+T ≤ 2*N) (cols : 3*d+C ≤ 2*M)
    (sides : 2*a+2*d ≤ U.sides.size + V.sides.size + 1) : J = 0 := by
  by_contra nz
  obtain ⟨i,p⟩ := peak nz
  obtain ⟨k,q⟩ := peak (switch_ne nz)
  have one := obstruction U cross row ta rows p (A:=k.val) (fun j b l t => q.top b l i j t)
  have two := obstruction V cross.swap col cd cols q (A:=i.val) (fun l b j t => p.top b j k l t)
  omega

#print axioms both
end
end Harborth.EvenStage.BundleAll
