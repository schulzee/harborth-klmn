import CubicDivisionTests
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {F K : Type} [Field F] [Field K] {n : ℕ}
set_option maxHeartbeats 1800000

open Polynomial
def tracePoly (J : Extract.Box K 7 n) (p : Coord) : K[X] :=
  ∑ e, ∑ h, C (J p.1 p.2 e h) * X^(e.val+h.val)

lemma trace_eval (J : Extract.Box K 7 n) (p : Coord) (x : K) :
    (tracePoly J p).eval x = Extract.at2 (J p.1 p.2) x x := by
  simp only [tracePoly,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,Extract.at2,pow_add,mul_assoc]

lemma trace_degree {J : Extract.Box K 7 n}
    (cap : ∀ f g e h, J f g e h ≠ 0 → e.val+h.val ≤ 7)
    (p : Coord) : (tracePoly J p).natDegree ≤ 7 := by
  apply natDegree_sum_le_of_forall_le
  intro e _
  apply natDegree_sum_le_of_forall_le
  intro h _
  by_cases z : J p.1 p.2 e h = 0
  · simp [z]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (cap _ _ _ _ z))

lemma trace_swap {J : Extract.Box K 7 n} (sy : Extract.Symm J)
    (p : Coord) (x : K) :
    (tracePoly J p).eval x = (tracePoly J p.swap).eval x := by
  rw [trace_eval,trace_eval]
  unfold Extract.at2
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun h _ => by rw [sy]; simp [Prod.swap]; ring

def GridCross (D : EvenStage.Data K 11 8) (J : Extract.Box K 7 n) : Prop :=
  ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    Extract.val J (D.u i) (D.x p) (D.u j) (D.x q) = 0

def AllTrace (D : EvenStage.Data K 11 8) (T : Fin 11 → Tournament (Fin 8)) : Prop :=
  ∀ (n : ℕ) (J : Extract.Box K 7 n), GridCross D J →
    ∀ r t : ℕ, (∀ f g e h, J f g e h ≠ 0 → f.val+g.val ≤ 6 ∧ e.val+r ≤ 9 ∧ h.val+t ≤ 9) →
      ∀ p q : ℕ, p+q ≤ 6 →
        ∑ i, lagrangeWeight D.x i ^ 2 * D.x i ^ (r+t) *
          response (T i) D.u (fun u v => Extract.val J u (D.x i) v (D.x i)) p q = 0

variable [Algebra (MvPolynomial (Fin 11) F) K] [IsFractionRing (MvPolynomial (Fin 11) F) K]
  {D : EvenStage.Data K 11 8} {T : Fin 11 → Tournament (Fin 8)} {w : Fin 8 → F}
  (sx : D.x = Family.Cubic.nodes F K)
  (su : D.u = fun i => algebraMap (MvPolynomial (Fin 11) F) K (MvPolynomial.C (w i)))
  (mom : AllTrace D T)

include sx su mom in
omit [IsFractionRing (MvPolynomial (Fin 11) F) K] in
lemma trace_nine {J : Extract.Box K 7 n} (sy : Extract.Symm J) (cr : GridCross D J)
    (cap : ∀ f g e h, J f g e h ≠ 0 → f.val+g.val ≤ 6 ∧ e.val ≤ 5 ∧ h.val ≤ 5) :
    Family.Cubic.Moments9 (fun i => check (T i) w) (tracePoly J) := by
  let ι : F →+* K := (algebraMap (MvPolynomial (Fin 11) F) K).comp MvPolynomial.C
  intro t k hk
  change ∑ i, lagrangeWeight (Family.Cubic.nodes F K) i ^ 2 * Family.Cubic.nodes F K i ^ k *
    (∑ j, ι (check (T i) w t j) * (tracePoly J j).eval (Family.Cubic.nodes F K i)) = 0
  rw [← sx]
  have cols : ι ∘ w = D.u := su.symm
  simp only [check_map,cols]
  rcases t with ⟨p,q⟩|p|p
  · by_cases b : p.val+q.val ≤ 6
    · let r := min k 4
      have kr : r+(k-r) = k := by unfold r; omega
      have z := mom n J cr r (k-r) (by
        intro f g e h nz
        have := cap f g e h nz
        unfold r
        omega) p.val q.val b
      rw [kr] at z
      rw [← z]
      refine sum_congr rfl fun i _ => ?_
      rw [check_response _ _ _ _ _ b]
      simp only [trace_eval,Extract.rows]
    simp [check,b]
  · refine sum_eq_zero fun i _ => ?_
    simp [check,sub_mul,sum_sub_distrib,ite_mul,trace_swap sy p]
  · by_cases b : p.1.val+p.2.val > 6
    · have h (x : K) : (tracePoly J p).eval x = 0 := by
        rw [trace_eval]
        refine sum_eq_zero fun e _ => sum_eq_zero fun h _ => ?_
        have z : J p.1 p.2 e h = 0 := by by_contra nz; have := cap _ _ _ _ nz; omega
        simp [z]
      simp [check,b,ite_mul,h]
    simp [check,b]

include sx su mom in
lemma trace_vanish [CharP F 2] (ind : SixColumn.Independent w) {J : Extract.Box K 7 n}
    (sy : Extract.Symm J) (cr : GridCross D J)
    (cap : ∀ f g e h, J f g e h ≠ 0 → f.val+g.val ≤ 6 ∧ e.val ≤ 5 ∧ h.val ≤ 5 ∧
      e.val+h.val ≤ 7) (f g : Fin 7) (i : Fin 11) :
    Extract.at2 (J f g) (D.x i) (D.x i) = 0 := by
  have inj : Function.Injective w := by
    intro p q eq
    apply D.hu
    rw [su]; simp only [eq]
  have z := Family.Cubic.traceZero (fun i => check (T i) w)
    (fun i => check_inj (T i) w inj ind) (tracePoly J)
    (trace_degree (fun f g e h nz => (cap f g e h nz).2.2.2))
    (trace_nine sx su mom sy cr (by
      intro f g e h nz
      have := cap f g e h nz
      omega))
  rw [← trace_eval J (f,g),z,eval_zero]
end
end Harborth.BasePaper.Spoke.Cubic

