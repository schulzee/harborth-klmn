import ResidueDoubleBasics
namespace Harborth.ResidueDouble
open Polynomial
noncomputable section
variable {K : Type} [Field K] [Infinite K] {n m : ℕ} {f : K → K}

open Classical in
def jet (f : K → K) : K :=
  if h : ∃ p : K[X], ∀ t, p.eval t = f t then (derivative h.choose).eval 0 else 0

theorem jet_poly (p : K[X]) (h : ∀ t, p.eval t = f t) : jet f = (derivative p).eval 0 := by
  have e : ∃ q : K[X], ∀ t, q.eval t = f t := ⟨p,h⟩
  have eq : e.choose = p := Polynomial.funext (fun t => (e.choose_spec t).trans (h t).symm)
  unfold jet
  rw [dif_pos e,eq]

theorem jet_zero : jet (fun _ : K => (0:K)) = 0 := by
  rw [jet_poly 0 (fun _ => eval_zero)]
  simp

theorem Deg.jet_family {F : K → K → K} (h : ∀ y, Deg n (fun x => F x y))
    (k : ∀ x, Deg m (F x)) : Deg m (fun y => jet (fun x => F x y)) := by
  obtain ⟨v,hv,_⟩ := samples n (∅ : Set K) Set.finite_empty
  let l := Lagrange.basis Finset.univ v
  refine Deg.eq (Deg.sum (F:=fun i y => (derivative (l i)).eval 0 * F (v i) y)
    (fun i => (k _).scale _)) ?_
  intro y
  rw [jet_poly (∑ i, l i * C (F (v i) y))]
  · simp [derivative_mul,eval_finsetSum]
  · intro t
    simpa only [eval_finsetSum,eval_mul,eval_C,l] using ((h y).recover hv t).symm

theorem jet_diag {F : K → K → K} (h : ∀ y, Deg n (fun x => F x y))
    (k : ∀ x, Deg m (F x)) :
    jet (fun t => F t t) = jet (fun t => F t 0) + jet (fun t => F 0 t) := by
  obtain ⟨v,hv,_⟩ := samples n (∅ : Set K) Set.finite_empty
  let l := Lagrange.basis Finset.univ v
  unfold Deg at k
  choose p _ he using k
  rw [jet_poly (∑ i, l i * p (v i)),jet_poly (∑ i, l i * C (F (v i) 0)),
    jet_poly (∑ i, C ((l i).eval 0) * p (v i))]
  · simp [derivative_mul,eval_finsetSum,he,Finset.sum_add_distrib]
  · intro t
    simpa only [eval_finsetSum,eval_mul,eval_C,he,l] using ((h t).recover hv 0).symm
  · intro t
    simpa only [eval_finsetSum,eval_mul,eval_C,l] using ((h 0).recover hv t).symm
  · intro t
    simpa only [eval_finsetSum,eval_mul,he,l] using ((h t).recover hv t).symm

theorem Deg.double (h : Deg n f) (x : K) (z : f x = 0)
    (j : jet (fun t => f (t+x)) = 0) :
    ∃ g, Deg (n-2) g ∧ (n < 2 → ∀ t, g t = 0) ∧ ∀ t, f t = (t-x)^2*g t := by
  obtain ⟨p,hp,e⟩ := h
  rw [jet_poly (p.comp (X+C x)) (fun t => by simp [e])] at j
  simp [derivative_comp,derivative_add] at j
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from (e x).trans z)
  rw [hq] at j
  simp [derivative_mul] at j
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from j)
  have eq : p = (X-C x)^2*r := by rw [hq,hr,pow_two,mul_assoc]
  have deg : r = 0 ∨ 2 + r.natDegree ≤ n := by
    by_cases h : r = 0
    · exact .inl h
    rw [eq,natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero x)) h,natDegree_pow,
      natDegree_X_sub_C] at hp
    exact .inr (by omega)
  refine ⟨fun t => r.eval t, ⟨r,?_,fun _ => rfl⟩,?_,?_⟩
  · rcases deg with rfl|d
    · simp
    omega
  · intro hn t
    simp [deg.resolve_right (by omega)]
  · intro t
    rw [← e,eq]
    simp

#print axioms jet_diag
#print axioms Deg.double
end
end Harborth.ResidueDouble
