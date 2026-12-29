import TenBoostDeriv
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n m j c k l h : ℕ}
    {x : Fin n → K} {z : Fin m → K}

def test (x : Fin n → K) (z : Fin m → K) (M : Fin n → Fin n → Fin m → Bool) :
    (K → K → K → K) →ₗ[K] K where
  toFun F := ∑ i, ∑ r, ∑ a, lagrangeWeight x i * lagrangeWeight x r * lagrangeWeight z a *
    (if M i r a then 1 else 0) * F (x i) (x r) (z a)
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun a _ => by ring

def Joint (x : Fin n → K) (z : Fin m → K) :=
  ∀ (v : Fin n → K) (w : Fin m → K), ∃ δ : Velocity K,
    (∀ i, δ (x i) = v i) ∧ ∀ a, δ (z a) = w a

lemma boost_diff (hx : Function.Injective x) (hz : Function.Injective z) (ind : Joint x z)
    (M : Fin n → Fin n → Fin m → Bool) (Q : K → K → K)
    (hc : c ≤ 1) (hj : 2*j+1 ≤ m+c) (hk : 2*k ≤ n) (hl : 2*l+1 < n)
    (hm : test x z M (fun x y z => (x+y)*Q x z^2*y^(2*h)*z^c) = 0) :
    test x z M (fun x y z => (x^k*y^l+x^l*y^k)*Q x z*y^h*z^j) = 0 := by
  obtain ⟨D,dx,dz⟩ := ind 0 (fun a => lagrangeWeight z a * z a ^ (2*j+1-c))
  obtain ⟨E,ex,_⟩ := ind (fun i => lagrangeWeight x i * x i ^ (2*k)) 0
  obtain ⟨O,ox,_⟩ := ind (fun i => lagrangeWeight x i * x i ^ (2*l+1)) 0
  let w i r a := (if M i r a then 1 else 0 : K) * Q (x i) (z a) * x r ^ h
  have e : ∑ i, ∑ r, ∑ a, boostTerm x z c i r a (w i r a) = 0 := by
    refine Eq.trans ?_ hm
    simp only [test,LinearMap.coe_mk,AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun a _ => ?_
    simp only [boostTerm,base,w]
    split <;> ring
  have f := third_sum hx hz hc hj D dz dx w e
  refine Eq.trans ?_ (boost_d hx hk hl E O ex ox
    (fun i r a => lagrangeWeight z a * z a ^ j * w i r a) f)
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun a _ => ?_
  unfold w
  ring

theorem boost (hx : Function.Injective x) (hz : Function.Injective z) (ind : Joint x z)
    (M : Fin n → Fin n → Fin m → Bool) (Q : K → K → K)
    (hc : c ≤ 1) (hm : ∀ h : ℕ, h ≤ 2 →
      test x z M (fun x y z => (x+y)*Q x z^2*y^(2*h)*z^c) = 0)
    (a b j : ℕ) (ha : 2*(a+1) ≤ n) (hb : 2*b ≤ n) (hj : 2*j+1 ≤ m+c) :
    test x z M (fun x y z => (x+y)*Q x z*x^a*y^b*z^j) = 0 := by
  let l := b-1
  let h := b-l
  have hh : h ≤ 1 := by unfold h l; omega
  have hl : 2*l+1 < n := by unfold l; omega
  have e := boost_diff hx hz ind M Q hc hj (by omega : 2*a ≤ n) hl (hm (h+1) (by omega))
  have f := boost_diff hx hz ind M Q hc hj ha hl (hm h (by omega))
  refine Eq.trans ?_ ((congrArg₂ (· + ·) e f).trans (zero_add _))
  rw [← map_add]
  congr 1
  funext x y z
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,show b = l+h by unfold h l; omega,pow_add,pow_succ,pow_succ]
  ring_nf
  simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]

#print axioms boost
end
end Harborth.EvenStage.Ten
