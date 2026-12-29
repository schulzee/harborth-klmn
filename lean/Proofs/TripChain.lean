import TripArcUpper
import TripTwo
import TripPerm
import TripDelete
import BaseFamilies

namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper
open Harborth.Upper (rectilinear rectilinear_le)

theorem drawings : Drawings Good cr rectilinear where
  normalize := by
    intro l m n _ _ _
    exact ⟨cr l m n, Nat.sInf_mem (s := Set.range (@count l m n))
      ⟨_, witness l m n⟩,le_rfl⟩
  inclusion := fun _ _ _ => cr_le_rectilinear _ _ _
  upper := fun _ _ _ => rectilinear_le _ _ _

theorem two : ∀ {m n}, 0 < m → 0 < n → B Good 2 m n := by
  rintro m n a b _ ⟨P,rfl⟩
  exact lower_two P a b

/-- The construction still needed from the three pencils and their kernels. -/
structure Projective (I : Triple Prop) : Prop where
  symI : ∀ {x y z}, O x → E y → O z → I x y z → I z y x
  two : ∀ {a b c w}, Good (2*a+1) (2*b+1) (2*(c+1)) w → I (2*a+1) (2*(c+1)) (2*b+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (W : AData K a b c w), ∀ t, W.Y t = 0 → W.α t = 0
  one : ∀ {a b c w}, Good (2*a+1) (2*(b+1)) (2*(c+1)) w →
    I (2*a+1) (2*(c+1)) (2*b+1) → I (2*a+1) (2*(b+1)) (2*c+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (W : BData K a b c w), Nonempty (Opposite W.diag ((2*a+1)*(c+1)))
  three : ∀ {a b c w}, 0 < c → Good (2*a+1) (2*b+1) (2*c+1) w → I (2*a+1) (2*c) (2*b+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Infinite K) (W : CData K a b c w) (F : Type),
      Nonempty (∀ v : W.diag, FaceData (Vec K (h a b c)) F v.val)

theorem Projective.geometry {I} (D : Projective I) : Geometry Good I where
  swap := TripArc.swap
  rev := TripArc.rev
  restrict := TripArc.restrict
  symI := D.symI
  two := D.two
  one := D.one
  three := D.three

theorem baseReal {I} (D : Projective I) (S : Small I) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n)
    (size : l ≤ 4 ∨ (l = 5 ∧ O m ∧ O n)) :
    cr l m n = H l m n ∧ rectilinear l m n = H l m n := by
  by_cases h : l = 2
  · subst l; exact exactOfBound drawings a b c (two b c)
  exact main D.geometry S drawings a b c (by omega)

theorem largerReal {I P} (D : Projective I) (F : OrderFacts I P) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n) (size : Published l m n) :
    cr l m n = H l m n ∧ rectilinear l m n = H l m n :=
  larger D.geometry F drawings two a b c size

theorem allReal {I} (D : Projective I) (all : AllI I) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n) :
    cr l m n = H l m n ∧ rectilinear l m n = H l m n :=
  allSizes D.geometry.model drawings all a b c

theorem even_transfer {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (x : B Good (2*a-1) (2*b) (2*c)) (y : B Good (2*a) (2*b-1) (2*c))
    (z : B Good (2*a) (2*b) (2*c-1)) :
    cr (2*a) (2*b) (2*c) = H (2*a) (2*b) (2*c) ∧
    rectilinear (2*a) (2*b) (2*c) = H (2*a) (2*b) (2*c) := by
  apply exactOfBound drawings (by omega) (by omega) (by omega)
  intro w hw
  obtain ⟨S,rfl,A,D,C⟩ := restrict_pos (by omega) (by omega) (by omega) hw
  exact all_even_three_axis_reduction ha hb hc S (fun i => x _ (A i))
    (fun i => y _ (D i)) (fun i => z _ (C i))

theorem census31 {I P : Triple Prop} {l m n : ℕ} (D : Projective I) (F : OrderFacts I P)
    (twelve : ∀ {o}, O o → I 9 12 o)
    (a : 0 < l) (b : 0 < m) (c : 0 < n) (h : l+m+n ≤ 31) :
    cr l m n = H l m n ∧ rectilinear l m n = H l m n := by
  let M := D.geometry.model
  have C := catalog M F
  have A := base M ⟨F.one,F.three,F.four⟩ two
  have small : ∀ {x y z}, 0 < x → 0 < y → 0 < z → x ≤ 7 → B Good x y z := by
    intro x y z hx hy hz s
    rcases show x ≤ 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by omega with u|rfl|rfl|rfl
    · exact A.low hx hy hz u
    · exact five M C A hy hz
    · exact six M C A hy hz
    · exact seven M C A hy hz
  have inputs : Inputs Good I := ⟨small,fun e h o _ => C.seven e (by omega) o,
    fun o _ => C.eight (.inr rfl) o,fun o _ => C.ten o,twelve⟩
  have earlier : Earlier Good := ⟨fun h k u => eight M C A h (by omega) (by omega),
    fun o => (last M C o).1⟩
  exact through31 M inputs drawings earlier a b c h

#print axioms drawings
#print axioms even_transfer
#print axioms allReal
#print axioms largerReal
#print axioms census31
end Harborth.TripArc
