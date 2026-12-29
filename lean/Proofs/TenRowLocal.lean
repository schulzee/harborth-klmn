import SevenRowLocal

/-! K567, §12. Nine-row version of the row moment argument.
The row exponent range from zero through four gives all nine powers. -/

namespace Harborth.EvenStage.Ten.Down
open Harborth.BasePaper.Spoke.Seven Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {d : ℕ}
set_option maxHeartbeats 2000000

omit [CharP K 2] in
lemma separate_nine (D : Data K 9 (2*d)) (T : Fin 9 → Tournament (Fin (2*d)))
    (Q : Fin 9 → K → K → K) (p q : ℕ)
    (z : ∀ t, t ≤ 8 → Z T D.x D.u Q p q t = 0) (i : Fin 9) :
    response (T i) D.u (Q i) p q = 0 := by
  have e : (fun b => lagWt D.x b ^ 2 * response (T b) D.u (Q b) p q) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero D.hx
    intro j
    exact z j.val (by omega)
  have nz : lagWt D.x i ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero D.hx i
  exact (mul_eq_zero.mp (congrFun e i)).resolve_left (pow_ne_zero 2 nz)

lemma shift_nine (D : Data K 9 (2*d)) (J : Func K) (k l : ℕ)
    (zero : ∀ p q : ℕ, p+2 ≤ d → q+2 ≤ d →
      D.quad D.lift (fun u s v y => (u+v) * J u s v y * u^p * v^q * s^k * y^l) = 0)
    (p q : ℕ) (hp : p < d) (hq : q < d) :
    D.quad D.lift (fun u s v y => J u s v y * s^k * y^l * (u^p * v^q + u^q * v^p)) = 0 := by
  let F (a b : ℕ) := D.quad D.lift (fun u s v y => J u s v y * s^k * y^l * (u^a * v^b))
  have step (a b : ℕ) (ha : a+2 ≤ d) (hb : b+2 ≤ d) : F (a+1) b = F a (b+1) := by
    rw [← sub_eq_zero,CharTwo.sub_eq_add,← zero a b ha hb]
    unfold F
    rw [← map_add]
    congr 1
    funext u s v y
    simp only [Pi.add_apply,pow_succ]
    ring
  have move (m a b : ℕ) (ha : a+m < d) (hb : b+m < d) : F (a+m) b = F a (b+m) := by
    induction m generalizing b with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc,step (a+m) b (by omega) (by omega),ih (b+1) (by omega) (by omega),
        show b+1+m = b+(m+1) by omega]
  have e : F p q = F q p := by
    rcases le_total p q with h|h
    · simpa only [show p+(q-p) = q by omega] using (move (q-p) p p (by omega) (by omega)).symm
    · simpa only [show q+(p-q) = p by omega] using move (p-q) q q (by omega) (by omega)
  rw [← sub_self (F q p),CharTwo.sub_eq_add]
  conv_rhs => lhs; rw [← e]
  unfold F
  rw [← map_add]
  congr 1
  funext u s v y
  simp only [Pi.add_apply,mul_add]

theorem local_zero [Infinite K] (D : Data K 9 (2*d)) (adj : Adjacency D.matrix)
    (ind : D.JointIndependent) (hd : 3 ≤ d) (J : Func K)
    (tr : ∀ i, ∃ Q : Tri K (2*d), Tri.Sym Q ∧ Tri.Width d Q ∧
      ∀ u v, J u (D.x i) v (D.x i) = Tri.value Q u v)
    (alt : ∀ u s, J u s u s = 0) (row : D.RowTrace (a:=4) adj J)
    (zero : ∀ p q k l : ℕ, p+2 ≤ d → q+2 ≤ d → k ≤ 4 → l ≤ 4 →
      D.quad D.lift (fun u s v y => (u+v) * J u s v y * u^p * v^q * s^k * y^l) = 0) :
    ∀ i u v, J u (D.x i) v (D.x i) = 0 := by
  choose Q sym cap val using tr
  have div (i) : Tri.Quot (2*d) (d-1) (Tri.value (Q i)) := by
    apply Tri.divide (sym i) (width_bound (cap i))
    · rw [show d-1+1=d by omega]
      exact cap i
    · exact Tri.diagonal_coeff D.hu (sym i) (D.tournaments adj i)
        (fun v => (val i v v).symm.trans (alt v _))
  choose G sg bg wg fac using div
  let T := D.tournaments adj
  have z (i) (p q : ℕ) (hp : p < d) (hq : q < d) :
      response (T i) D.u (Tri.value (G i)) p q = 0 := by
    apply separate_nine D T (fun i => Tri.value (G i)) p q _ i
    intro t ht
    let k := min t 4
    let l := t-k
    have hk : k ≤ 4 := min_le_right _ _
    have hl : l ≤ 4 := by unfold l k; omega
    rw [show t=k+l by unfold l k; omega, row (fun i => Tri.value (G i))
      (fun j x y => by rw [val,fac,CharTwo.sub_eq_add]) p q k l hp.le hq hk hl]
    exact shift_nine D J k l (fun a b ha hb => zero a b k l ha hb hk hl) p q hp hq
  intro i u v
  have gz : G i = 0 := by
    apply quotient_zero D.hu (joint_columns ind) (T i) (sg i) (wg i) (by omega)
    intro p q hp hq
    rw [← z i p q (by omega) (by omega)]
    simp only [SixColumn.evenResponse,SixColumn.response,SixColumn.MM,SixColumn.M,
      SixColumn.wt,entry,response,mul_sum,sum_mul,lagWt_eq_lagrangeWeight,CharTwo.sub_eq_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [val,fac,gz]
  simp [Tri.value]

theorem local_diag [Infinite K] (D : Data K 9 (2*d)) (adj : Adjacency D.matrix)
    (ind : D.JointIndependent) (hd : 3 ≤ d) (J : Func K)
    (tr : ∀ i, ∃ Q : Tri K (2*d), Tri.Sym Q ∧ Tri.Width d Q ∧
      ∀ u v, J u (D.x i) v (D.x i) = Tri.value Q u v)
    (diag : ∀ p k l : ℕ, p < d → k ≤ 4 → l ≤ 4 → (k=l ∨ k=l+1) →
      D.quad D.matrix (fun u s v y => (u+v) * J u s v y * u^p * v^p * s^k * y^l) = 0)
    (off : ∀ i j a b, i ≠ j → a ≠ b →
      D.matrix i a j b * J (D.u a) (D.x i) (D.u b) (D.x j) = 0) :
    ∀ i u, J u (D.x i) u (D.x i) = 0 := by
  choose Q sym cap val using tr
  let T := D.tournaments adj
  have zi (p : ℕ) (hp : p < d) (t : ℕ) (ht : t ≤ 8) :
      Z T D.x D.u (fun i => Tri.value (Q i)) p p t = 0 := by
    let k := (t+1)/2
    let l := t/2
    rw [show t=k+l by unfold k l; omega,← diag p k l hp (by unfold k; omega)
      (by unfold l; omega) (by unfold k l; omega)]
    simp only [Z,Data.quad,LinearMap.coe_mk,AddHom.coe_mk]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp only [response,mul_sum,sum_mul,lagWt_eq_lagrangeWeight,val,pow_add]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases h : a = b
      · subst b; simp [CharTwo.add_self_eq_zero]
      have e : tourEntry (K:=K) ((T i).adj a b) = D.matrix i a i b := by
        simp only [T,Data.tournaments,if_neg h,Data.matrix]
        split <;> simp
      rw [e,CharTwo.sub_eq_add]
      ring
    · intro j _ ne
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      by_cases h : a = b
      · subst b; simp [CharTwo.add_self_eq_zero]
      have e := off i j a b (Ne.symm ne) h
      linear_combination (lagrangeWeight D.x i * lagrangeWeight D.x j *
        lagrangeWeight D.u a * lagrangeWeight D.u b * (D.u a+D.u b) *
        D.u a^p * D.u b^p * D.x i^k * D.x j^l) * e
  have independent : Tri.Independent D.u := fun i =>
    joint_columns ind (fun j => if i = j then 1 else 0)
  intro i u
  rw [val]
  exact Tri.alternating D.hu (by omega) independent (sym i) (width_bound (cap i)) (T i)
    (fun p hp => separate_nine D T (fun a => Tri.value (Q a)) p p (zi p hp) i) u

#print axioms local_zero
#print axioms local_diag
end
end Harborth.EvenStage.Ten.Down
