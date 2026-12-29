import BaseConcrete
import PencilModel

/-! The projective witnesses for regular polygonal drawings. No conversion
to continuous arcs is needed. At most one proper crossing per edge pair
makes each positive count odd, so the all-odd case needs no extra slots. -/
namespace Harborth.BasePaper
open Harborth.Upper Harborth.BasePaper.Pencil
open scoped Classical
noncomputable section

namespace PL
variable {l m n : ℕ} (P : PL l m n)

def headlineStars : TripArc.Stars l m n :=
  ⟨P.pos,P.inj,P.pieces,P.rev,P.path,P.regular,
    fun a b c x y _ => P.clean a b c x y,P.order,P.distinct,P.spokes⟩

theorem headline_weight (e d : Edge l m n) : P.headlineStars.wt e d = P.wt e d := by
  rw [TripArc.Stars.wt]
  split
  · exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (P.once _ _ _ _ (edge_color e) (edge_color d)))
  · symm; exact by_contra fun h => ‹¬ Separate e d› (P.sep h)

theorem headline_count : P.headlineStars.cr = P.cr := by
  simp only [TripArc.Stars.cr,headline_weight,cr]

theorem headline_full :
    P.headlineStars.cr + Fintype.card (Extra P.headlineStars) ≤ P.cr := by
  have z (e d : Edge l m n) : excess P.headlineStars e d = 0 := by
    apply if_neg
    rintro ⟨⟨_,pos⟩,eq⟩
    rw [headline_weight] at eq
    exact pos.ne' eq
  simp only [Extra,Fintype.card_sigma,Fintype.card_fin,z,Finset.sum_const_zero,add_zero,headline_count,
    le_refl]

end PL

theorem headlineProjective : Projective ConditionI where
  symI := transfer.symI
  two := by
    rintro a b c w ⟨P,rfl⟩ h
    let thisIsChar := charTwo (2*a+1) (2*b+1) (2*(c+1))
    let := Pencil.infinite (l:=2*a+1) (m:=2*b+1) (n:=2*(c+1)) (by omega)
    refine ⟨_,inferInstance,thisIsChar,dataA _ P.headlineStars P.headline_count.le (transfer.two h P.headlineStars) ?_ ?_⟩
    · intro v
      apply starRanks.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega
    · intro v eq
      apply starRanks.odd <;> rcases v with _|(_|_) <;> simp [cap,degree] at * <;> omega
  one := by
    rintro a b c w ⟨P,rfl⟩ h1 h2
    let D := P.headlineStars
    let thisIsChar := charTwo (2*a+1) (2*(b+1)) (2*(c+1))
    let := Pencil.infinite (l:=2*a+1) (m:=2*(b+1)) (n:=2*(c+1)) (by omega)
    refine ⟨_,inferInstance,thisIsChar,dataB _ D P.headline_count.le (transfer.oneP h1 D) (transfer.oneQ h2 D) ?_ ?_ ?_⟩
    · intro v
      apply starRanks.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega
    · intro j
      apply starRanks.odd <;> (try simp [degree]) <;> omega
    · intro i
      apply starRanks.pairs <;> omega
  three := by
    rintro a b c w hc ⟨P,rfl⟩ h
    let D := P.headlineStars
    let thisIsChar := charTwo (2*a+1) (2*b+1) (2*c+1)
    let := Pencil.infinite (l:=2*a+1) (m:=2*b+1) (n:=2*c+1) (by omega)
    refine ⟨_,inferInstance,thisIsChar,this,dataC_full _ D P.headline_full (transfer.three hc h D) ?_ (Spectrum.spectral_full a b c hc D)⟩
    intro v
    apply starRanks.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega

#print axioms PL.headline_full
#print axioms headlineProjective
end
end Harborth.BasePaper
