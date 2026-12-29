import Even47Grid
import Even47Moment
namespace Harborth.Even47.Cube
open Finset Module LinearMap
noncomputable section
variable {a d j : ℕ}
abbrev U (a d j : ℕ) := Fin (a-j) × Fin (d-j)
abbrev Test (a d j : ℕ) := Fin (a+j) × Fin (d+j)
abbrev Coef (a d j : ℕ) := Box a d j → K a d
def P (a d : ℕ) := Nat.clog 2 (2 * (max a d)^2)

def high (a d j : ℕ) : Coef a d j →ₗ[K a d] (U a d j × Fin (P a d) → K a d) where
  toFun f t := if h : a+d-P a d+t.2.val < a+d then
    f (t.1.1,t.1.2,⟨_,h⟩) else 0
  map_add' := by intros; ext1 t; split <;> rename_i h <;> simp [h]
  map_smul' := by intros; ext1 t; split <;> rename_i h <;> simp [h]

def extra (D : B1 a d) (j : ℕ) : Matrix (Test a d j × Fin (P a d)) (Box a d j) (K a d) :=
  Matrix.of fun h i =>
    ∑ p : A a, ∑ q : A d, ∑ t : T a d,
      weight (s (d:=d)) p * weight (u (a:=a)) q * weight lam t *
      algebraMap F (K a d) (D.R (.inl (p,q)) (.inr t)) *
      s p ^ (h.1.1.val + i.1.val) * u q ^ (h.1.2.val + i.2.1.val) *
      lam t ^ (a+d+h.2.val + i.2.2.val)

/-- D6.1. The last kernel imposes the extra moments for width k-P of the interpolant. -/
def common (D : B1 a d) (j : ℕ) : Submodule (K a d) (Coef a d j) :=
  ker (zeroA a d j).mulVecLin ⊓ ker (zeroB a d j).mulVecLin ⊓
    ker (moments D j).mulVecLin ⊓ ker (high a d j) ⊓ ker (extra D j).mulVecLin

private theorem cut {k M V : Type} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup V] [Module k V] (S : Submodule k M) (f : M →ₗ[k] V)
    (W : Submodule k V) [FiniteDimensional k W] (h : S ≤ W.comap f) :
    finrank k S ≤ finrank k (S ⊓ ker f : Submodule k M) + finrank k W := by
  let g := f.comp S.subtype
  have hg : range g ≤ W := by
    rintro _ ⟨x,rfl⟩
    exact h x.property
  have hk : (ker g).map S.subtype ≤ S ⊓ ker f := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  have hk' := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hk'
  rw [← g.finrank_range_add_finrank_ker, add_comm]
  exact add_le_add hk' (Submodule.finrank_mono hg)

private theorem cutPi {k M I : Type} [Field k] [Fintype I] [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] (S : Submodule k M) (f : M →ₗ[k] (I → k)) :
    finrank k S ≤ finrank k (S ⊓ ker f : Submodule k M) + Fintype.card I := by
  simpa [finrank_pi] using cut S f ⊤ (by simp)

private theorem cost {k M I J V : Type} [Field k] [Fintype I] [Fintype J]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M] [AddCommGroup V] [Module k V]
    (S : Submodule k M) (z : M →ₗ[k] (I → k)) (f : M →ₗ[k] V) (r : (J → k) →ₗ[k] V) :
    finrank k (S ⊓ (range r).comap f : Submodule k M) ≤
      finrank k (S ⊓ ker z ⊓ ker f : Submodule k M) + (Fintype.card I + Fintype.card J) := by
  let B := S ⊓ (range r).comap f
  have b := cutPi B z
  have c := cut (B ⊓ ker z) f (range r) (inf_le_left.trans inf_le_right)
  have e := Submodule.finrank_mono (show B ⊓ ker z ⊓ ker f ≤ S ⊓ ker z ⊓ ker f from
    inf_le_inf (inf_le_inf inf_le_left le_rfl) le_rfl)
  have g := r.finrank_range_le
  rw [finrank_pi] at g
  change finrank k B ≤ _
  omega
private theorem total (a d j p : ℕ) (hj : j ≤ min a d) :
    2*d*(a-j) + (a+j)*(2*d) + (a-j)*(d-j)*p + (a+j)*(d+j)*p ≤
      (4+5*p)*(max a d)^2 := by
  have h := le_min_iff.mp hj
  have ha := le_max_left a d
  have hd := le_max_right a d
  have e : 2*d*(a-j) + (a+j)*(2*d) = 4*a*d := by
    rw [mul_comm (a+j), ← mul_add, show a-j+(a+j)=2*a by omega]; ring
  rw [e]
  calc
    _ ≤ 4*max a d*max a d + max a d*max a d*p + (2*max a d)*(2*max a d)*p := by gcongr <;> omega
    _ = _ := by ring

theorem common_cost (D : B1 a d) (hj : j ≤ min a d) :
    finrank (K a d) (spaceA D j) ≤ finrank (K a d) (common D j) + (4+5*P a d)*(max a d)^2 ∧
    finrank (K a d) (spaceB D j) ≤ finrank (K a d) (common D j) + (4+5*P a d)*(max a d)^2 := by
  let S := ker (zeroA a d j).mulVecLin ⊓ ker (zeroB a d j).mulVecLin ⊓ ker (moments D j).mulVecLin
  have c := cutPi S (high a d j)
  have e := cutPi (S ⊓ ker (high a d j)) (extra D j).mulVecLin
  have x := cost (ker (zeroA a d j).mulVecLin) (zeroB a d j).mulVecLin
    (moments D j).mulVecLin (rhsA a d j).mulVecLin
  have y := cost (ker (zeroB a d j).mulVecLin) (zeroA a d j).mulVecLin
    (moments D j).mulVecLin (rhsB a d j).mulVecLin
  rw [inf_comm (ker (zeroB a d j).mulVecLin) (ker (zeroA a d j).mulVecLin)] at y
  simp only [U,Test,A,Fintype.card_prod,Fintype.card_fin] at c e x y
  have t := total a d j (P a d) hj
  have v := total d a j (P a d) (min_comm a d ▸ hj)
  rw [max_comm, mul_comm (d-j) (a-j), mul_comm (d+j) (a+j)] at v
  unfold spaceA spaceB common
  dsimp [S] at c e
  constructor
  · refine x.trans ((Nat.add_le_add_right (c.trans (Nat.add_le_add_right e _)) _).trans ?_)
    rw [add_assoc, add_assoc]; exact Nat.add_le_add_left (by omega) _
  · refine y.trans ((Nat.add_le_add_right (c.trans (Nat.add_le_add_right e _)) _).trans ?_)
    rw [add_assoc, add_assoc]; exact Nat.add_le_add_left (by omega) _

#print axioms common_cost
end
end Harborth.Even47.Cube
