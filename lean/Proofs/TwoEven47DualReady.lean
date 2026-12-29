import TwoEven47DualTail
import TwoEven47InjectAPI

/-! R95 §11. The two systems can differ at level zero. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open Harborth.TwoEven47.Exchange (scalar)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 1000000

variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

def Prepared (G : B1 a b) (J : Poly a b) : Prop :=
  ∃ T T', Ready G T J ∧ Ready (dual G) (swapT T') (swap J) ∧
    (∀ i, 0 < i → T.r i = T'.r i)

theorem Core.swap (h : Core G T J) : Core (dual G) (swapT T) (Inject.swap J) := by
  refine ⟨h.toRegular.swap,?_,?_,vanish_swap h.vanJ⟩
  · rw [← swap_center]
    exact span_swap h.cen (by intros; omega)
  · rw [← swap_rev,h.sym]

theorem Next.swap (h : Next G T J) : Next (dual G) (swapT T) (Inject.swap J) := by
  refine ⟨h.toStrong.swap,?_,?_,vanish_swap h.vanJ⟩
  · rw [← swap_center]
    exact span_swap h.cen (by intros; omega)
  · rw [← swap_rev,h.sym]

#print axioms Core.swap
#print axioms Next.swap
end
end Harborth.TwoEven47.Inject
