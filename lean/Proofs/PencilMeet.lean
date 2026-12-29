import PencilMeetC
import PencilTransfer
import PencilStarRank

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Chain Harborth.MainConjecture

/-- The all-odd case uses all distinct pairs of independent edges with
a proper crossing. The other two cases need only odd pairs. -/
theorem projective_full (R : StarRanks) (S : SpectralFull) : TripArc.Projective ConditionI where
  symI := transfer.symI
  two := by
    intro a b c w g h
    let thisIsChar := charTwo (2*a+1) (2*b+1) (2*(c+1))
    let := infinite (l:=2*a+1) (m:=2*b+1) (n:=2*(c+1)) (by omega)
    refine ⟨_,inferInstance,thisIsChar,continuousA _ g (transfer.two h) ?_ ?_⟩
    · intro D v
      apply R.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega
    · intro D v eq
      apply R.odd <;> rcases v with _|(_|_) <;> simp [cap,degree] at * <;> omega
  one := by
    rintro a b c w ⟨P,rfl⟩ h1 h2
    obtain ⟨D,hw⟩ := TripArc.stars P
    let thisIsChar := charTwo (2*a+1) (2*(b+1)) (2*(c+1))
    let := infinite (l:=2*a+1) (m:=2*(b+1)) (n:=2*(c+1)) (by omega)
    refine ⟨_,inferInstance,thisIsChar,dataB _ D hw (transfer.oneP h1 D) (transfer.oneQ h2 D) ?_ ?_ ?_⟩
    · intro v
      apply R.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega
    · intro j
      apply R.odd <;> (try simp [degree]) <;> omega
    · intro i
      apply R.pairs <;> omega
  three := by
    rintro a b c w hc ⟨P,rfl⟩ h
    obtain ⟨D,hw⟩ := full_stars P
    let thisIsChar := charTwo (2*a+1) (2*b+1) (2*c+1)
    let := infinite (l:=2*a+1) (m:=2*b+1) (n:=2*c+1) (by omega)
    refine ⟨_,inferInstance,thisIsChar,this,dataC_full _ D hw (transfer.three hc h D) ?_ (S a b c hc D)⟩
    intro v
    apply R.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega

theorem model_full (S : SpectralFull) : Model TripArc.Good ConditionI :=
  (projective_full starRanks S).geometry.model

theorem all_full (S : SpectralFull) (hI : AllI ConditionI)
    {l m n : ℕ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    TripArc.cr l m n = H l m n ∧ rectilinear l m n = H l m n :=
  TripArc.allReal (projective_full starRanks S) hI hl hm hn

#print axioms model_full
#print axioms all_full
end Harborth.BasePaper.Pencil
