import Even47Isotropic
import Even47LeadingValue
import Even47Chain
import Even47CopyPolygon

namespace Harborth.Even47.Ordered
open Finset Module LinearMap Harborth.Even47.Cube Limits
noncomputable section
variable {a d : ℕ} (D : B1 a d)

def basic (z : Pair a d) : (Base a d → K a d) →ₗ[K a d] K a d :=
  ∑ i : Base a d, (s z.1.1 ^ i.1.1.val * u z.1.2 ^ i.1.2.val *
    s z.2.1 ^ i.2.1.val * u z.2.2 ^ i.2.2.val) • LinearMap.proj i

def sample {n j : ℕ} (x : K a d) (r : A a) (q : A d) :
    (U a d j × Fin n → K a d) →ₗ[K a d] K a d where
  toFun v := gridValue v x r q
  map_add' := by intros; simp [gridValue,mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [gridValue,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def side (z : Pair a d) : Strips D →ₗ[K a d] K a d :=
  ∑ c : Level a d,
    let l : Strips D →ₗ[K a d] ↥(col D c.val) × ↥(row D c.val) := LinearMap.proj c
    let f := (col D c.val).subtype.comp ((LinearMap.fst _ _ _).comp l)
    let g := (row D c.val).subtype.comp ((LinearMap.snd _ _ _).comp l)
    (u z.1.2 ^ (d-1+c.val) / (s z.1.1 + s z.2.1)) •
      ((sample (j:=c.val+4) (s z.1.1) z.2.1 z.2.2).comp f) +
    (s z.1.1 ^ (a-1+c.val) / (u z.1.2 + u z.2.2)) •
      ((sample (j:=c.val+4) (u z.1.2) z.2.1 z.2.2).comp g)

def value (z : Pair a d) : Domain D →ₗ[K a d] K a d :=
  (basic z).comp (LinearMap.fst _ _ _) +
  ((side D z).coprod (side D z.swap)).comp (LinearMap.snd _ _ _)

def evaluation : Domain D →ₗ[K a d] Values D :=
  (LinearMap.pi fun z : ↥(crossings D) => value D z.val).prod
    (LinearMap.pi fun z : ↥(crossings D) => value D z.val.swap)

theorem dimension_bound (inj : Function.Injective (evaluation D))
    (iso : ∀ f g, pairing D (evaluation D f) (evaluation D g) = 0) :
    (a-1)^2*(d-1)^2 + 2*(∑ c ∈ Icc 1 (min a d-1), retained D c) ≤ gridCount D := by
  have h := rank_bound D _ iso
  rw [finrank_range_of_inj inj,domain_dim] at h
  exact h

#print axioms dimension_bound
end
end Harborth.Even47.Ordered
