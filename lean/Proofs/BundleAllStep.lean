import BundleAllLines
import EvenStageDual

/-! Proposition 3, on either axis. The embedding below chooses distinct
heavy targets even when both sets of extreme rows overlap. -/
namespace Harborth.EvenStage.BundleAll
open Finset OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {m n r s N A B G H : ℕ}

def pick (count : G ≤ N) (_many : G + 2*H ≤ 2*N) : Fin G ↪ Fin N where
  toFun i := ⟨if i.val+H < N then i.val else i.val+(N-G),by split <;> omega⟩
  inj' := by
    intro i j e
    apply Fin.ext
    have z := congrArg (@Fin.val N) e
    dsimp at z
    split_ifs at z <;> omega

lemma heavy (count : G ≤ N) (many : G+2*H ≤ 2*N) (i : Fin G) :
    H ≤ (pick count many i).val ∨ (pick count many i).val+H < N := by
  change H ≤ (if i.val+H < N then i.val else i.val+(N-G)) ∨ (if i.val+H < N then i.val else i.val+(N-G))+H < N
  split <;> omega

theorem step {D : Data K r s} (U : Bundle D N) (J : Array4 K m n) (cross : Crossing D J)
    (h : I m) (top : ∀ i j k l, J i j k l ≠ 0 → i.val ≤ h.val)
    (cap : ∀ j k l, J h j k l ≠ 0 → k.val ≤ A ∧ l.val ≤ B ∧ j.val ≤ G)
    (size : A+B+3 ≤ U.sides.size) (count : G+1 ≤ N) (many : G+1+2*(h.val+1) ≤ 2*N) :
    ∀ j k l, J h j k l = 0 := by
  intro j k l
  apply interpolate (A:=G) (D.hx.comp (U.axis.injective.comp (pick count many).injective))
    (fun w => J h w k l) _ univ (by simp) _ j
  · intro w hw
    by_contra nz
    exact hw.not_ge (cap _ _ _ nz).2.2
  intro t _
  exact ends U J cross h top (A:=A) (B:=B)
    (fun b i v z => ⟨(cap b i v z).1,(cap b i v z).2.1⟩) size _ (heavy count many t) k l

lemma swap_val (J : Array4 K m n) (x y z w : K) :
    OrderOne.Shift.val (switch J) z w x y = OrderOne.Shift.val J x y z w := by
  let F (i : I m × I m) (k : I n × I n) := J i.1 i.2 k.1 k.2 * x^i.1.val * y^i.2.val *
    z^k.1.val * w^k.2.val
  have e := sum_comm (s:=univ) (t:=univ) (f:=F)
  simp only [Fintype.sum_prod_type,F] at e
  unfold OrderOne.Shift.val
  rw [e]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by unfold switch; ring

lemma Crossing.swap {D : Data K r s} {J : Array4 K m n} (cross : Crossing D J) :
    Crossing D.transpose (switch J) := by
  intro i p j q hi hp z
  rw [swap_val]
  exact cross p i q j hp hi z

#print axioms step
#print axioms Crossing.swap
end
end Harborth.EvenStage.BundleAll
