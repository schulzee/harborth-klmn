import EvenStageLift

/-! The highest coefficient of (u-v)Q determines the highest strip of Q.
This removes AtTop from the input to the order-one proof. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Tri Polynomial
noncomputable section
variable {K : Type} [Field K] {n a d N : ℕ}

def pack (f : Fin n → K) := ∑ i, C (f i) * X ^ i.val

lemma pack_eval (f : Fin n → K) (x : K) : (pack f).eval x = ∑ i, f i * x^i.val := by
  simp [pack,eval_finsetSum]

lemma pack_coeff (f : Fin n → K) (i : Fin n) : (pack f).coeff i.val = f i := by
  unfold pack
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ ne
  simp [coeff_C_mul,coeff_X_pow,show i.val ≠ j.val from fun e => ne (Fin.ext e.symm)]

lemma slice_top [Infinite K] (hd : 2 ≤ d) {P : K[X]} (v : K)
    (f : Tri K (2*d)) (w : Width d f)
    (eq : ∀ u, P.eval u = (u-v)*value f u v) (p : Fin (2*d)) (hp : p.val=d-1) :
    P.coeff d = ∑ j, f p j * v^j.val := by
  let g (i : Fin (2*d)) := ∑ j, f i j * v^j.val
  have pe : P = pack g * (X-C v) := by
    apply Polynomial.funext
    intro u
    rw [eq,eval_mul,pack_eval,eval_sub,eval_X,eval_C,mul_comm (u-v)]
    congr 1
    simp only [value,g,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have z : (pack g).coeff d = 0 := by
    let t : Fin (2*d) := ⟨d,by omega⟩
    change (pack g).coeff t.val = 0
    rw [pack_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    have zero : f t j = 0 := by
      by_contra bad
      exact lt_irrefl d (w t j bad).1
    rw [zero,zero_mul]
  rw [pe,mul_sub,coeff_sub,coeff_mul_C,z,zero_mul,sub_zero]
  conv => lhs; arg 2; rw [show d=p.val+1 by omega]
  rw [coeff_mul_X,pack_coeff]

lemma strip_top [Infinite K] (hd : 2 ≤ d)
    {A : Strip K a d} {W : Func K} (B : Bounds N A W)
    {x : Fin (2*a) → K} {f : Fin (2*a) → Tri K (2*d)}
    (width : ∀ b, Width d (f b)) (h : ∀ b u v, W u (x b) v (x b) = (u-v)*value (f b) u v) :
    AtTop x f A := by
  intro b p q hp
  let g (i : Fin (2*d)) := ∑ e, ∑ t, A i e t * x b ^ (e.val+t.val)
  have eq : pack (f b p) = pack g := by
    apply Polynomial.funext
    intro v
    obtain ⟨P,_,lead,ev⟩ := B.col (x b) v (x b)
    rw [pack_eval,← slice_top (P:=P) hd v (f b) (width b)
      (fun u => (ev u).trans (h b u v)) p hp, lead,pack_eval]
    simp only [g,stripValue,Finset.sum_mul,pow_add]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun t _ => by ring
  by_cases e : q < p
  · rw [upper,if_pos e,← pack_coeff (f b p) q,eq,pack_coeff]
  rw [upper,if_neg e]
  symm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have z : A q i j = 0 := by
    by_contra ne
    have bound := (B.support q i j ne).1
    omega
  rw [z,zero_mul]

#print axioms strip_top
end
end Harborth.EvenStage.OrderOne

