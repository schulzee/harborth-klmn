import PencilExtend
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.TripArc Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c i j k : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def swapNodes : Nodes K m l n where
  s := L.t
  t := L.s
  w k := (L.w k)⁻¹
  hs := L.ht
  ht := L.hs
  hw := inv_injective.comp L.hw
  ns := L.nt
  nt := L.ns
  nw k := inv_ne_zero (L.nw k)
  triple j i k := by
    rw [mul_comm,← div_eq_mul_inv]
    exact (mixed L i j k).symm

def swapMon (u : Mon a b c) : Mon b a c :=
  ⟨(u.val.2,u.val.1),by
    obtain ⟨h1,h2⟩ := u.property
    dsimp; omega⟩

lemma swapMon_inj : Function.Injective (@swapMon a b c) := by
  intro x y h
  exact Subtype.ext (Prod.ext (congrArg (fun z => z.val.2) h) (congrArg (fun z => z.val.1) h))

lemma swap_point (e : Edge m l n) :
    point (swapNodes L) e = (point L (swapE e)).swap := by
  rcases e with ⟨j,i⟩|(⟨i,k⟩|⟨k,j⟩) <;>
    simp [point,swapNodes,swapE,div_eq_mul_inv,mul_comm]

lemma swap_ev (u : Mon a b c) (e : Edge m l n) :
    ev (swapNodes L) (swapMon u) e = ev L u (swapE e) := by
  rw [ev,swap_point,ev]
  exact mul_comm _ _

theorem Valid.swap (h : Valid l m n a b c) : Valid m l n b a c := by
  let := charTwo m l n
  let L := generic m l n
  let F := swapFlip m l n
  have ind : AlgebraicIndependent (ZMod 2) (labels (swapNodes L)) := by
    apply invert_indep ((generic_indep m l n).comp _ F.v.injective)
    rintro (_|(_|_))
    · left; rfl
    · left; rfl
    · right; rfl
  intro D
  obtain ⟨D',hD⟩ := flip_stars D F (by
    rintro (_|(_|_)) (_|(_|_)) <;> simp [F,swapFlip,swapV,color])
  refine transport L D (swapNodes L) D' swapMon swapMon_inj F.p hD (fun _ => 1) ?_
    (generic_joint _ D' ind (h D'))
  intro u e
  rw [one_mul]
  exact swap_ev L u e

#print axioms Valid.swap
end
end Harborth.BasePaper.Pencil
