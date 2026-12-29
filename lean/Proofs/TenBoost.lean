import TenBoostRule
import TenDefs
namespace Harborth.EvenStage.Ten
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n m k l : ℕ}

omit [CharP K 2] in
lemma to_square (U : (K → K → K → K) →ₗ[K] K) (Q : K → K → K)
    (deg : ∃ A : Fin k → Fin l → K, ∀ x z, Q x z = ∑ i, ∑ j, A i j * x^i.val * z^j.val)
    (c : ℕ) (mom : ∀ p b j : ℕ, p < k → b ≤ 4 → j < l+c →
      U (fun x y z => (x+y)*Q x z*x^p*y^b*z^j) = 0)
    (h : ℕ) (hh : h ≤ 2) : U (fun x y z => (x+y)*Q x z^2*y^(2*h)*z^c) = 0 := by
  obtain ⟨A,ha⟩ := deg
  have e : (fun x y z => (x+y)*Q x z^2*y^(2*h)*z^c) =
      ∑ i, ∑ j, A i j • (fun x y z => (x+y)*Q x z*x^i.val*y^(2*h)*z^(j.val+c)) := by
    funext x y z
    rw [sq]
    conv_lhs => enter [1,1,2,2]; rw [ha]
    simp only [Finset.sum_apply,Finset.mul_sum,Finset.sum_mul,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [e,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,mom _ _ _ i.isLt (by omega) (by omega),smul_zero]

theorem one_boost (D : Data K 9 10) (ind : D.JointIndependent) (r : Row) (Q : K → K → K)
    (deg : ∃ A : Fin 4 → Fin 2 → K, ∀ u y, Q u y = ∑ i, ∑ j, A i j * u^i.val * y^j.val)
    (mom : ∀ p q l : ℕ, p ≤ 3 → q ≤ 4 → l ≤ 2 →
      VV D r (fun u v y => (u+v)*Q u y*u^p*v^q*y^l) = 0)
    (p q l : ℕ) (hp : p ≤ 4) (hq : q ≤ 5) (hl : l ≤ 4) :
    VV D r (fun u v y => (u+v)*Q u y*u^p*v^q*y^l) = 0 := by
  have ji : Joint D.u D.x := by
    intro v w
    obtain ⟨δ,h,k⟩ := ind w v
    exact ⟨δ,k,h⟩
  exact boost D.hu D.hx ji (vmask D r) Q (le_refl 1)
    (to_square _ Q deg 1 (fun p q l hp hq hl => mom p q l (by omega) hq (by omega)))
    p q l (by omega) (by omega) (by omega)

theorem two_boost (D : Data K 9 10) (ind : D.JointIndependent) (r : Row) (t : Col)
    (W : K → K → K)
    (deg : ∃ A : Fin 2 → Fin 4 → K, ∀ s v, W s v = ∑ i, ∑ j, A i j * s^i.val * v^j.val)
    (mom : ∀ k q l : ℕ, k ≤ 1 → q ≤ 3 → l ≤ 4 →
      HH D r t (fun s v y => (s+y)*W s v*s^k*v^q*y^l) = 0)
    (k q l : ℕ) (hk : k ≤ 3) (hq : q ≤ 5) (hl : l ≤ 4) :
    HH D r t (fun s v y => (s+y)*W s v*s^k*v^q*y^l) = 0 := by
  let M := fun i j a => hmask D r t i a j
  have switch (k q l : ℕ) :
      HH D r t (fun s v y => (s+y)*W s v*s^k*v^q*y^l) =
      test D.x D.u M (fun s y v => (s+y)*W s v*s^k*y^l*v^q) := by
    simp only [HH,test,LinearMap.coe_mk,AddHom.coe_mk,M]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have e := boost D.hx D.hu ind M W (by decide : 0 ≤ 1)
    (to_square (test D.x D.u M) W deg 0 (fun p b j hp hb hj =>
      (switch p j b).symm.trans (mom p j b (by omega) (by omega) hb)))
  rw [switch]
  exact boost D.hx D.hu ind M W (le_refl 1)
    (to_square (test D.x D.u M) W deg 1 (fun p b j hp hb hj =>
      e p b j (by omega) (by omega) (by omega))) k l q (by omega) (by omega) (by omega)

#print axioms one_boost
#print axioms two_boost
end
end Harborth.EvenStage.Ten
