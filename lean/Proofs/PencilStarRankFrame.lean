import PencilStarRankBasis
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

open Harborth.Upper
variable {l m n c C : ℕ} {v : V l m n} [CharP K 2]
    {L : Nodes K l m n} (D : TripArc.Stars l m n)

structure Frame (L : Nodes K l m n) (v : V l m n) (I : Type) [Fintype I] where
  edge : I → Edge l m n
  inc : ∀ i, incident v (edge i)
  onto : ∀ e, incident v e → e ∈ Set.range edge
  inj : Function.Injective (fun i => arg L v (edge i))
  size : Fintype.card I = degree v
  moments : ∀ c C, c+C+1 = n → ∀ d, d+2 ≤ degree v →
    ∑ i, lambda L c C v (edge i) * (arg L v (edge i)) ^ d = 0

variable (A : Frame L v I)
namespace Frame
omit [CharP K 2] in
lemma edge_inj : Function.Injective A.edge :=
  fun _ _ e => A.inj (congrArg (arg L v) e)

omit [CharP K 2] in
lemma pos_inj : Function.Injective (fun i => D.order v (other v (A.edge i))) := by
  intro i j e
  obtain ⟨oi,ci⟩ := other_incident (A.inc i)
  obtain ⟨oj,cj⟩ := other_incident (A.inc j)
  have h : other v (A.edge i) = other v (A.edge j) := by
    by_contra ne
    exact D.distinct _ _ _ ci cj ne e
  rw [← h] at oj
  exact A.edge_inj (unique_edge (A.inc i) (A.inc j) oi oj (fun t => ci (congrArg color t)))

omit [CharP K 2] in
def number (size : p+q = degree v) : I ≃ Fin (p+q) :=
  letI := LinearOrder.lift' _ (A.pos_inj D)
  (Fintype.orderIsoFinOfCardEq I (A.size.trans size.symm)).symm.toEquiv

omit [CharP K 2] in
lemma number_lt (size : p+q = degree v) (i j : I) :
    A.number D size i < A.number D size j ↔
    D.order v (other v (A.edge i)) < D.order v (other v (A.edge j)) := by
  letI := LinearOrder.lift' _ (A.pos_inj D)
  exact (Fintype.orderIsoFinOfCardEq I (A.size.trans size.symm)).symm.lt_iff_lt

def data (hn : c+C+1 = n) (size : p+q = degree v) : Data K I p q where
  x i := arg L v (A.edge i)
  w i := lambda L c C v (A.edge i)
  idx := A.number D size
  inj := A.inj
  ne i := mul_ne_zero (mul_ne_zero (μ_ne L _) (rho_ne L _ _ _)) (rho_ne L _ _ _)
  mom d hd := A.moments c C hn d (by omega)

end Frame
end
end Harborth.BasePaper.Pencil.Star
