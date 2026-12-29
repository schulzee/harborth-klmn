import PencilMeet
import PencilSpectralFull

/-! The projective reduction on the continuous graph model. -/
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Chain Harborth.MainConjecture

theorem concrete_projective : TripArc.Projective ConditionI :=
  projective_full starRanks Spectrum.spectral_full

theorem concrete_model : Model TripArc.Good ConditionI :=
  concrete_projective.geometry.model

theorem harborth_of_condition (hI : AllI ConditionI)
    {l m n : ℕ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    TripArc.cr l m n = H l m n ∧ rectilinear l m n = H l m n :=
  TripArc.allReal concrete_projective hI hl hm hn

#print axioms concrete_projective
#print axioms concrete_model
#print axioms harborth_of_condition
end Harborth.BasePaper.Pencil
