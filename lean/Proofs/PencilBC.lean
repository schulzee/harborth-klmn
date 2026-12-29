import PencilExtend
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.TripArc Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c i j k : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def bcV : V l n m → V l m n
  | .inl i => .inl i
  | .inr (.inl k) => .inr (.inr k)
  | .inr (.inr j) => .inr (.inl j)

def bcE : Edge l n m → Edge l m n
  | .inl (i,k) => .inr (.inr (k,i))
  | .inr (.inl (k,j)) => .inr (.inl (j,k))
  | .inr (.inr (j,i)) => .inl (i,j)

def bcFlip (l m n : ℕ) : Flip l m n l n m where
  v := ⟨bcV,bcV,by rintro (_|(_|_)) <;> rfl,by rintro (_|(_|_)) <;> rfl⟩
  p := ⟨bcE,bcE,by rintro (_|(_|_)) <;> rfl,by rintro (_|(_|_)) <;> rfl⟩
  left := by rintro (_|(_|_)) <;> rfl
  right := by rintro (_|(_|_)) <;> rfl

def bcNodes : Nodes K l n m where
  s i := (L.s i)⁻¹
  t k := (L.w k)⁻¹
  w j := (L.t j)⁻¹
  hs := inv_injective.comp L.hs
  ht := inv_injective.comp L.hw
  hw := inv_injective.comp L.ht
  ns i := inv_ne_zero (L.ns i)
  nt k := inv_ne_zero (L.nw k)
  nw j := inv_ne_zero (L.nt j)
  triple i k j := by
    rw [← mul_inv,mul_comm]
    exact inv_injective.ne (L.triple i j k)

def bcMon (u : Mon a b c) : Mon a c b := by
  have hx : r u < b+c+1 := u.val.1.isLt
  have hy : s u < a+c+1 := u.val.2.isLt
  have ht : c ≤ r u + s u ∧ r u + s u ≤ a+b+c := u.property
  exact ⟨(⟨r u,by omega⟩,⟨a+b+c-(r u+s u),by omega⟩),by dsimp; omega⟩

lemma bcMon_inj : Function.Injective (@bcMon a b c) := by
  intro x y h
  have hr : r x = r y := congrArg (@r a c b) h
  have hs : a+b+c-(r x+s x) = a+b+c-(r y+s y) := congrArg (@s a c b) h
  have hx : r x + s x ≤ a+b+c := x.property.2
  have hy : r y + s y ≤ a+b+c := y.property.2
  have sy : s x = s y := by omega
  exact Subtype.ext (Prod.ext (Fin.ext hr) (Fin.ext sy))

lemma bc_point (e : Edge l n m) :
    point (bcNodes L) e = ((point L (bcE e)).1 / (point L (bcE e)).2,(point L (bcE e)).2⁻¹) := by
  rcases e with ⟨i,k⟩ | (⟨k,j⟩|⟨j,i⟩)
  · simp [point,bcNodes,bcE]; field_simp [L.ns i,L.nw k]
  · simp [point,bcNodes,bcE]; field_simp [L.nt j,L.nw k]
  · simp [point,bcNodes,bcE,div_eq_mul_inv,mul_comm]

lemma point_ne (e : Edge l m n) : (point L e).2 ≠ 0 := by
  rcases e with ⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩)
  · exact L.ns i
  · exact mul_ne_zero (L.nw k) (L.nt j)
  · exact L.ns i

lemma bc_ev (u : Mon a b c) (e : Edge l n m) :
    ev (bcNodes L) (bcMon u) e = ((point L (bcE e)).2 ^ (a+b+c))⁻¹ * ev L u (bcE e) := by
  rw [ev,bc_point,ev]
  let y := (point L (bcE e)).2
  let x := (point L (bcE e)).1
  change (x/y)^r u * (y⁻¹)^(a+b+c-(r u+s u)) = (y^(a+b+c))⁻¹ * (x^r u * y^s u)
  have hy : y ≠ 0 := point_ne L _
  have ht : r u + s u ≤ a+b+c := u.property.2
  have eq : y ^ (a+b+c) = y ^ (a+b+c-(r u+s u)) * (y^r u * y^s u) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel ht]
  rw [eq,div_pow,inv_pow]
  field_simp

theorem Valid.bc (h : Valid l m n a b c) : Valid l n m a c b := by
  let := charTwo l n m
  let L := generic l n m
  let F := bcFlip l n m
  have ind : AlgebraicIndependent (ZMod 2) (labels (bcNodes L)) := by
    apply invert_indep ((generic_indep l n m).comp _ F.v.injective)
    rintro (_|(_|_)) <;> right <;> rfl
  intro D
  obtain ⟨D',hD⟩ := flip_stars D F (by
    rintro (_|(_|_)) (_|(_|_)) <;> simp [F,bcFlip,bcV,color])
  exact transport L D (bcNodes L) D' bcMon bcMon_inj F.p hD
    (fun e => ((point L (bcE e)).2 ^ (a+c+b))⁻¹) (bc_ev L)
    (generic_joint _ D' ind (h D'))

#print axioms Valid.bc
end
end Harborth.BasePaper.Pencil
