import PencilStarRankBridge
import PencilStarRankSpokes
import PencilStarRankSym
import PencilStarRankOpposite

/-!
Local star lemma, in the three forms used by the projective proof.
The proof works over any characteristic-two field for distinct nodes.
Testing against decomposable alternating tensors and using the moment
identities replaces the star kernel by the triangular matrix "folded".
Cut the order at a chosen spoke r, and take f supported on the next
q+1 spokes, including r. The contraction H has that same support.
Its two endpoint values are precisely the weighted diagonal values.
If the diagonal is zero, H has support of size at most q-1 ≤ p,
so orthogonality to the p-dimensional test space forces H = 0.
Induction on the cyclic distance then gives symmetry. For p = q+1
the initial q+1 support bound already forces H = 0. For p = q, a
test vanishing on the interior equates the two weighted endpoints.
-/
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

open Harborth.Upper
variable {l m n c C : ℕ} {v : V l m n} [CharP K 2]
    {L : Nodes K l m n} (D : TripArc.Stars l m n)

theorem localSym (L : Nodes K l m n) (v : V l m n) (hn : c+C+1=n)
    (size : p+q = degree v) (hp : 0 < p) (hq : 0 < q) (pq : q ≤ p+1) :
    LocalSym L D c C p q v := by
  obtain ⟨J,fJ,⟨A⟩⟩ := hasFrame L v
  intro z hz diag
  exact (A.data D hn size).symmetric hp hq pq z (A.kernel D hn size z hz)
    (fun i => diag _ (A.inc i))

theorem localOdd (L : Nodes K l m n) (v : V l m n) (hn : c+C+1=n)
    (size : q+1+q = degree v) : LocalOdd L D c C q v := by
  obtain ⟨J,fJ,⟨A⟩⟩ := hasFrame L v
  intro z hz e he
  obtain ⟨i,rfl⟩ := A.onto _ he
  exact (A.data D hn size).odd_zero rfl z (A.kernel D hn size z hz) i

theorem localPairs (L : Nodes K l m n) (i : Fin l) (hn : c+C+1=n)
    (size : p+p = m+n) (hp : 0 < p) : LocalPairs L D c C p i := by
  let A := frameA L i
  let B := A.data D hn size
  refine ⟨fun r => B.shift r p,fun r => B.shift_twice rfl r,
    fun r => (B.halves hp r).symm,?_⟩
  intro z hz r
  have eq (j) : B.w j * B.entry z j j =
      μ L (starA i j) * value z (nodeA L i j) (nodeA L i j) := by
    change lambda L c C (.inl i) (starA i j) *
      value z (arg L (.inl i) (starA i j)) (arg L (.inl i) (starA i j)) = _
    have a : arg L (.inl i) (starA i j) = nodeA L i j := by cases j <;> rfl
    simp [a,lambda,rho]
  exact (eq r).symm.trans ((B.opposite hp z (A.kernel D hn size z hz) r).trans (eq _))

end
end Harborth.BasePaper.Pencil.Star

namespace Harborth.BasePaper.Pencil
theorem starRanks : StarRanks where
  sym := by
    intro l m n c C p q D v hn size hp hq _ pq
    let := charTwo l m n
    exact Star.localSym D _ v hn size hp hq pq
  odd := by
    intro l m n c C q D v hn size _
    let := charTwo l m n
    exact Star.localOdd D _ v hn size
  pairs := by
    intro l m n c C p D i hn size hp
    let := charTwo l m n
    exact Star.localPairs D _ i hn size hp

#print axioms starRanks
end Harborth.BasePaper.Pencil
