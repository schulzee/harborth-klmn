import FourColumnInversionScale
namespace Harborth.BasePaper.Spoke.Four
open NoPole Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

def slotP (p : I a h) (x s : K) : K[X] :=
  C x ^ expU p * C s ^ hor p * (1+X*C x*C s)^col p

lemma inc_slot (p : I a h) (x s : K) :
    inc K (slotP p x s) = scaledSlot p (cst K x) (cst K s) := by
  simp only [slotP,scaledSlot,unitFactor,map_pow,map_mul,map_add,map_one]
  rfl

def runP (B : I a h → I a h → K[X]) (x s v y : K) :=
  ∑ p, ∑ q, B p q * slotP p x s * slotP q v y

lemma inc_run (B : I a h → I a h → K[X]) (x s v y : K) :
    inc K (runP B x s v y) = run B (cst K x) (cst K s) (cst K v) (cst K y) := by
  simp only [runP,run,map_sum,map_mul,inc_slot]

lemma initial_run (B : I a h → I a h → K[X]) (x s v y : K) :
    (runP B x s v y).eval 0 = ∑ p, ∑ q, low B p q *
      (x ^ expU p * s ^ hor p) * (v ^ expU q * y ^ hor q) := by
  simp [runP,slotP,low,eval_finsetSum]

def cubic (p : I a h) (s : K) : K[X][X] :=
  X ^ expU p * C (C s ^ hor p) * (1+C (X*C s)*X)^col p

lemma cubic_deg (p : I a h) (s : K) : (cubic p s).natDegree < 4 := by
  have bound : (1 + C (X*C s)*X : K[X][X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) (show (C (C s ^ hor p)).natDegree ≤ 0 by simp)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ bound)))) ?_
  have := p.hk
  have := p.hj
  unfold expU hor col
  omega

lemma cubic_slot (p : I a h) (s : K) (x : Fr K) :
    eval₂ (inc K) x (cubic p s) = scaledSlot p x (cst K s) := by
  simp only [cubic,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eval₂_add,eval₂_one,
    map_mul,map_pow,scaledSlot,unitFactor,δ,cst,RingHom.comp_apply]
  ring

lemma expand_cubic (P : K[X][X]) (hP : P.natDegree < 4) (x : Fr K) :
    (∑ i : Fin 4, x^i.val * inc K (P.coeff i.val)) = eval₂ (inc K) x P := by
  have e := congrArg (eval₂RingHom (inc K) x) (P.as_sum_range_C_mul_X_pow' hP)
  rw [Fin.sum_univ_eq_sum_range (fun n => x^n * inc K (P.coeff n))]
  rw [map_sum] at e
  refine Eq.trans ?_ e.symm
  refine sum_congr rfl fun i _ => ?_
  change _ = eval₂ (inc K) x (C _ * X^i)
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,mul_comm]

def project (B : I a h → I a h → K[X]) (s v y : K) (i : Fin 4) : K[X] :=
  ∑ p, ∑ q, B p q * (cubic p s).coeff i.val * slotP q v y

lemma project_run (B : I a h → I a h → K[X]) (s v y : K) (x : Fr K) :
    (∑ i : Fin 4, x^i.val * inc K (project B s v y i)) =
      run B x (cst K s) (cst K v) (cst K y) := by
  simp only [project,run,map_sum,map_mul,mul_sum,inc_slot]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← cubic_slot p s x,← expand_cubic _ (cubic_deg p s),mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma project_eval (B : I a h → I a h → K[X]) (s v y x : K) :
    (∑ i : Fin 4, x^i.val * (project B s v y i).eval 0) = (runP B x s v y).eval 0 := by
  have e : (∑ i : Fin 4, C x^i.val * project B s v y i) = runP B x s v y := by
    apply inc_inj
    simp only [map_sum,map_mul,map_pow,inc_run]
    exact project_run B s v y (cst K x)
  rw [← e]
  simp [eval_finsetSum]

end
end Harborth.BasePaper.Spoke.Four
