import SpokeNoPoleSmall
import SpokeDelta
import PencilTransfer

/-! Section 5, Proposition (Exclusion of the pole-free case), and the
first corollary in Section 6. All labels below are the actual rational
function labels of the projective problem. -/
namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Pencil Coupled
noncomputable section
variable {a d h m n L : ℕ}
abbrev Base (a d h : ℕ) := Field3 (2*a+1) (2*d) (2*h+1)
abbrev grid (a d h : ℕ) := termGrid (2*a+1) (2*d) (2*h+1)
abbrev center (a d h : ℕ) := centers (2*a+1) (2*d) (2*h+1)

variable (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : PolyMat (Base a d h) a d h)

theorem fixed_reduction (hd : 0 < d) : NoPole.Reduction (grid a d h) D := by
  let := charTwo (2*a+1) (2*d) (2*h+1)
  let := Pencil.infinite (l:=2*a+1) (m:=2*d) (n:=2*h+1) (by omega)
  obtain ⟨φ,hs,ht,_⟩ := NoPole.delta_field_map (2*a+1) (2*d) (2*h+1)
  intro T ne tr zs bd
  exact NoPole.delta_reduction φ _ _ _ hs ht (generic _ _ _).nt hd ne tr zs bd

theorem no_pole (ha : 0 < a) (hd : 0 < d)
    (van : Vanish (grid a d h) (center a d h) D F) (sy : ∀ p q, F p q = F q p)
    (ord : Orders F m n) : ∃ L, Data (grid a d h) D F m n L := by
  let := charTwo (2*a+1) (2*d) (2*h+1)
  let := Pencil.infinite (l:=2*a+1) (m:=2*d) (n:=2*h+1) (by omega)
  exact data_of_reduction ha hd (generic _ _ _).ns (generic _ _ _).nt
    (centers_inj _ _ _) (fixed_reduction D hd) van sy ord

theorem positive_pole (ha : 0 < a) (hd : 0 < d)
    (van : Vanish (grid a d h) (center a d h) D F) (sy : ∀ p q, F p q = F q p)
    (ord : Orders F m n) (pol : PoleOrder F n L) : 0 < L := by
  obtain ⟨b,data⟩ := no_pole D F ha hd van sy ord
  obtain ⟨p,q,e,eq⟩ := data.high.witness
  have := pol.lower p q e
  have := data.high.positive
  omega

theorem pole_of_failure (ha : 0 < a) (hd : 0 < d)
    (bad : ¬ Joint (generic (2*a+1) (2*d) (2*h+1)) D a d h) :
    ∃ (F : PolyMat (Base a d h) a d h) (m n L : ℕ),
      (∀ p q, F p q = F q p) ∧ (∀ p, F p p = 0) ∧
      Vanish (grid a d h) (center a d h) D F ∧ Data (grid a d h) D F m n L := by
  obtain ⟨F,ne,sy,z,van⟩ := fixed_obstruction D bad
  obtain ⟨m,n,ord⟩ := orders_exist ne
  obtain ⟨L,data⟩ := no_pole D F ha hd van sy ord
  exact ⟨F,m,n,L,sy,z,van,data⟩

theorem five_four (h : ℕ) : Valid 5 4 (2*h+1) 2 2 h := by
  intro D
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,data⟩ :=
    pole_of_failure (a:=2) (d:=2) D (by decide) (by decide) bad
  let := charTwo 5 4 (2*h+1)
  have := data.small (generic _ _ _).nt
  omega

theorem condition_five_four (h : ℕ) : ConditionI 5 4 (2*h+1) :=
  (condition_iff 2 h 2).mpr (five_four h).bc

#print axioms no_pole
#print axioms positive_pole
#print axioms pole_of_failure
#print axioms condition_five_four
end
end Harborth.BasePaper.Spoke
