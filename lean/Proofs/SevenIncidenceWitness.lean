import SevenFirstMoment
import SevenIncidenceExtract
import SevenTraceGeneric
import SevenTrace
import SevenDivideTop
import SevenDivideDeriv
import TripSix
/-! Move the degeneration back to a single grid over the generic field. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Finset Coupled Extract NoPole
open Harborth.EvenStage Pencil
noncomputable section
variable {K : Type} [Field K] {d h : ℕ}
set_option maxHeartbeats 1900000

lemma high_cap [CharP K 2] (E : EvenStage.Data K 7 (2*d)) (hd : 5 ≤ d)
    (C : Coeff K 3 d 2) (r : Fin 7) (t : Fin (2*d))
    (ind : E.JointIndependent) (adj : Adjacency E.matrix)
    (f : First (E.along (root r t)) (E.tournaments adj)
      (fun a b j => E.matrix a t b j - E.matrix r t b j) (eval C) (pStrip C)) :
    ∀ a, C a ≠ 0 → a.val.1.1.val < d ∧ a.val.2.1.val < d := by
  refine first_cap E (by omega) C (first_zero (E:=E.along (root r t)) ind ?_ f)
  intro i j k
  simp only [EvenStage.Data.matrix,CharTwo.sub_eq_add,CharTwo.add_sq]
  split_ifs <;> simp

theorem witness (w : Witness 3 d h 2) :
    5 ≤ d ∧ ∃ (E : EvenStage.Data (Base 3 d h) 7 (2*d))
      (r : Fin 7) (t : Fin (2*d)) (C : Coeff (Base 3 d h) 3 d 2),
      C ≠ 0 ∧ E.JointIndependent ∧ orthogonal E.matrix ∧ Adjacency E.matrix ∧
      (∀ i, E.x i ≠ 0) ∧ C ∈ (E.along (root r t)).space 3 d 2 1 ∧
      (∀ v, Deg (d-3) (fun u => topH C u v)) ∧
      SevenMoment.Moments E.x E.u E.matrix r (topH C) := by
  have hd := w.bounds.2.2.2.1
  obtain ⟨D,F,m,n,sy,_,van,data⟩ := w
  let := charTwo 7 (2*d) (2*h+1)
  let := Pencil.infinite (l:=7) (m:=2*d) (n:=2*h+1) (by omega)
  let G := grid 3 d h
  let E := evenData D G.s G.t G.hs G.ht
  have hs : ∀ i, G.s i ≠ 0 := (generic _ _ _).ns
  have ht : ∀ j, G.t j ≠ 0 := (generic _ _ _).nt
  have big := lower (by omega) ht data
  let r : Fin 7 := 0
  let t : Fin (2*d) := ⟨0,by omega⟩
  obtain ⟨φ,fs,ft⟩ := row_inverse_map 3 d h
  obtain ⟨T,nz,mem,deg,mom⟩ := extract big data sy van hs ht
    (grid_row_independent 3 d h) φ fs ft r t
  refine ⟨big,E,r,t,T,nz,grid_independent (a:=3) D,
    evenData_orthogonal D _ _ _ _,evenData_adj D _ _ _ _,hs,mem,deg,?_⟩
  have e : E.matrix = SevenMoment.ribbon D (Base 3 d h) := by
    funext a i b j
    exact evenData_matrix D G.s G.t G.hs G.ht a i b j
  rw [e]
  exact mom

#print axioms witness
#print axioms high_cap
end
end Harborth.BasePaper.Spoke.Seven
