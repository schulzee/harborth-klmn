import TwoEven47BridgeMake
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

variable {C X Y : Poly a b}
theorem build_both (ha : 2 ≤ a) (hb : 2 ≤ b)
    (A : Row G (gapA a b) (capA a b) U X) (B : Row G (gapB a b) (capB a b) V Y)
    (mid : CentralPiece G C) (mid' : CentralPiece (dual G) (swap (rev C)))
    (eq : D = C + (X + rev Y))
    (gone : Vanish G D) (di : ∀ i p, tab D i p i p = 0)
    (test : Grid.form G (tab D) (Ordered.rev (tab Y)) = 0)
    (other : Grid.form G (tab X) (tab D) = 0) : Both G D U V X Y := by
  constructor
  · apply build_input ha hb A B mid eq gone di
    change Positive.M G (tab _) = 0
    rw [map_mul tab,map_mul tab,tab_wz]
    rw [← Positive.via] at test
    exact test
  · apply build_input hb ha
      (swap_row B (by unfold gapA gapB;intros;omega) (by unfold capA capB;intros;omega))
      (swap_row A (by unfold gapA gapB;intros;omega) (by unfold capA capB;intros;omega)) mid'
    · have radd (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add _ _ _
      rw [eq,radd,radd,rev_rev,map_add,map_add,swap_rev X,add_comm (rev (swap X))]
    · apply vanish_swap
      intro i p q r hp hi e
      rw [tab_rev]
      apply gone q r i p hp.symm hi.symm
      rw [← e]
      exact G.separate _ _ (by simp [ends,hp,hi])
    · intro i p
      rw [tab_swap,tab_rev]
      change Exchange.scalar (tab D p i p i) = 0
      rw [di,map_zero]
    · rw [← swap_wz,← map_mul swap,← map_mul swap,M_swap]
      change Exchange.scalar (Positive.M G (tab _)) = 0
      rw [map_mul tab,map_mul tab,tab_wz,tab_rev,mul_right_comm,Positive.via,other,map_zero]

#print axioms build_both

end
end Harborth.TwoEven47.Inject
