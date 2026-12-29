import CubicField
import CubicIncidence
import CubicStar
import CubicDivisionGrid
import SevenTrace
import SevenTraceGeneric
import TripGap

/-! Extract the same polynomial in the original symmetric-box coordinates
and the alternating coordinates with the switched row and trace identities. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Coupled Pencil Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {h m n : ℕ}
set_option maxHeartbeats 1600000
open Harborth.EvenStage Extract NoPole

structure Ready [CharP K 2] (E : EvenStage.Data K 11 8)
    (C : Coeff K 5 4 3) (J : Extract.Box K 7 8) (w : K) (η : Fin 11 → Fin 8 → Bool) : Prop where
  adj : Adjacency E.matrix
  orth : orthogonal E.matrix
  ind : E.JointIndependent
  col : Collapse E 0 η
  mem : C ∈ (E.along (root 0 0)).space 5 4 3 1
  high : ∀ s v y, top C s v y = w*s^3
  nz : J ≠ 0
  sy : Extract.Symm J
  cap : Extract.Support 5 4 3 J
  cross : GridCross E J
  repr : ∀ u s v y, Extract.val J u s v y = EvenStage.eval C u s v y

theorem prepare [CharP (Base 5 4 h) 2] (W : Witness 5 4 h 3) :
    ∃ (E : EvenStage.Data (Base 5 4 h) 11 8), ∃ C J w η, E.x = (grid 5 4 h).s ∧
      E.u = (grid 5 4 h).t ∧ Ready E C J w η := by
  obtain ⟨D,F,m,n,sy,_,van,data⟩ := W
  let := Pencil.infinite (l:=11) (m:=8) (n:=2*h+1) (by decide)
  let G := grid 5 4 h
  let E := evenData D G.s G.t G.hs G.ht
  have hs : ∀ i, G.s i ≠ 0 := (generic _ _ _).ns
  have ht : ∀ j, G.t j ≠ 0 := (generic _ _ _).nt
  obtain ⟨b,hb,scalar⟩ := scalar_form data ht
  obtain ⟨η,col⟩ := collapse data 0 b hb scalar
  obtain ⟨φ,fs,ft⟩ := row_inverse_map 5 4 h
  obtain ⟨c,B,J,r⟩ := Extract.reduced data sy van hs ht φ fs ft
  have keys : Keys.Tests (E.along (root 0 0)) 3 (fun u s v y => (u+v)*(s+y)*Extract.val J u s v y) := by
    simp_rw [← r.factor]
    exact Keys.tests D data hs ht φ fs ft c (initial B) r.red 0 0
  have ho := evenData_orthogonal D G.s G.t G.hs G.ht
  have ad := evenData_adj D G.s G.t G.hs G.ht
  obtain ⟨C,ev,_⟩ := alternation (a:=5) (d:=4) E (root 0 0) (by decide) (by decide)
    (by decide) (path_root _ _) ho ad (grid_row_independent 5 4 h) r.sym r.cap r.cross keys
  have fac (u s v y) : initial B u s v y = (u+v)*(s+y)*EvenStage.eval C u s v y := by
    rw [ev,r.factor]
  obtain ⟨w,hw⟩ := cstar (G:=G) hs ht fs ft r.act r.coeff fac scalar
  refine ⟨E,C,J,w,η,rfl,rfl,ad,ho,grid_independent D,col,⟨?_,?_⟩,hw,r.nz,r.sym,r.cap,r.cross,
    fun u s v y => (ev u s v y).symm⟩
  · intro p i q j pq ij bit
    rw [ev]
    exact r.cross p i q j pq ij bit
  · apply Keys.Tests.keys
    simp_rw [ev]
    exact keys

#print axioms prepare
end
end Harborth.BasePaper.Spoke.Cubic
