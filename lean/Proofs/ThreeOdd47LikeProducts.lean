import ThreeOdd47Products

/-! R96 Lemma 7.1. -/
namespace Harborth.ThreeOdd47.Slot
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S T : System a b} {l g h : ℕ}

theorem likeA (hs : Lift G S) (ht : Lift G T) (hg : g ≤ l-1) (hh : h ≤ l) :
    M G (wz * mono g h 0 0 * S.A.r l * rev (T.A.r 0)) = 0 := by
  apply like_tail
  · intro d i hi
    apply early_free G d i g h (hs.dimA (l+i)) (ht.dimA d)
    unfold shapeA; intros; omega
  · intro d
    apply hs.vanA
    apply vtest d g h (ht.dimA d)
    unfold shapeA testA; intros; omega

#print axioms likeA

theorem likeB (hs : Lift G S) (ht : Lift G T) (hg : g ≤ l-1) (hh : h ≤ l) :
    M G (wz * mono g h 0 0 * S.B.r l * rev (T.B.r 0)) = 0 := by
  apply like_tail
  · intro d i hi
    apply early_free G d i g h (hs.dimB (l+i)) (ht.dimB d)
    unfold shapeB; intros; omega
  · intro d
    apply hs.vanB
    apply vtest d g h (ht.dimB d)
    unfold shapeB testB; intros; omega

#print axioms likeB

theorem likeC (hs : Central G S) (ht : Central G T) (hg : g ≤ l-1) (hh : h ≤ l) :
    M G (wz * mono g h 0 0 * S.A.r l * rev (T.A.r 0)) = 0 := by
  apply like_tail
  · intro d i hi
    apply early_free G d i g h (hs.dimA (l+i)) (ht.dimA d)
    intros; omega
  · intro d
    apply hs.vanA
    apply vtest d g h (ht.dimA d)
    intros; omega

#print axioms likeC

end
end Harborth.ThreeOdd47.Slot
