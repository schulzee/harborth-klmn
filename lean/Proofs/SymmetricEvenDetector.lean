import SixColumnDetector

/-! Section 2, symmetric detectors (a)–(c) of the K3mn/K4mn paper.
Box sizes count coefficients, so a size d box has degree at most d-1. -/
namespace Harborth.SixColumn
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n d : ℕ} {u : Fin n → K} {B T : Sq n K}

def evenResponse (u : Fin n → K) (T B : Sq n K) (p q : ℕ) :=
  response u T (fun i j => (u i + u j)*B i j) p q

/-- Both coefficient counts up to n/2 are allowed, including equality.
The smaller exponents from mixed derivations recover B after division. -/
theorem symmetric_square (hu : Function.Injective u) (ind : Independent u) (ht : Tour T)
    (hn : 2*d ≤ n) (h : Box u B d) (s : ∀ i j, B i j = B j i)
    (z : ∀ p q, p < d → q < d → evenResponse u T B p q = 0) : B = 0 := by
  cases d with
  | zero =>
    funext i j
    exact M_inj hu (lagrangeWeight_ne_zero hu) (v := B i) (fun k hk => h.1 i _ hk) j
  | succ d =>
    let C := fun i j => (u i + u j)*B i j
    have zC : ∀ p q, p < d+1 → q < d+1 → response u T C p q = 0 := z
    have alt : Alt B := by
      refine ⟨s,diagonal_square_le hu ind ht hn h s ?_⟩
      rw [← test_box hu h zC]
      congr 1
      funext i j
      unfold C
      ring
    obtain ⟨G,div,hg,_⟩ := divide_box hu (by omega) h alt
    have eq : value u (fun i j => T i j * u i * B i j ^ 2) = 0 := by
      rw [← test_box hu (times_x hg) zC]
      congr 1
      funext i j
      unfold C
      rw [div i j]
      ring
    exact interior_square hu ind ht (by omega) h alt (fun p q hp hq =>
      square_response hu ind ht eq p q (by omega) (by omega))

lemma evenResponse_swap (ht : Tour T) (hn : 2*d ≤ n) (h : Box u B d)
    (s : ∀ i j, B i j = B j i) (p q : ℕ) (hp : p+1 < d) :
    evenResponse u T B q p = evenResponse u T B p q := by
  let H := fun i j => T i j * ((u i+u j)*B i j)
  have e (i j) : Function.swap H i j + H i j = (u i+u j)*B i j := by
    by_cases ne : j = i
    · subst j; simp [H,Function.swap,CharTwo.add_self_eq_zero]
    simp only [H,Function.swap,s j i,add_comm (u j) (u i),← add_mul,ht.2 j i ne,one_mul]
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add]
  change MM u (wt u) H q p + MM u (wt u) H p q = 0
  rw [← MM_flip _ _ H p q]
  have add : MM u (wt u) (Function.swap H) p q + MM u (wt u) H p q =
      MM u (wt u) (fun i j => (u i+u j)*B i j) p q := by
    simp only [MM,M,← sum_add_distrib,← add_mul,← mul_add,e]
  rw [add,← MM_flip]
  have van (j : Fin n) :
      M u (wt u) (fun i => (u i+u j)*B i j) p = 0 := by
    calc
      _ = M u (wt u) (fun i => B i j) (p+1) +
          u j * M u (wt u) (fun i => B i j) p := by
        simp only [M,pow_succ,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [h.2 j _ (by omega),h.2 j _ (by omega),mul_zero,zero_add]
  unfold MM
  simp only [van]
  simp [M]

theorem full_square (hu : Function.Injective u) (ind : Independent u) (ht : Tour T)
    (hn : 2*d ≤ n) (h : Box u B d) (s : ∀ i j, B i j = B j i)
    (z : ∀ p q, p+1 < d → q < d → evenResponse u T B p q = 0)
    (top : evenResponse u T B (d-1) (d-1) = 0) : B = 0 := by
  apply symmetric_square hu ind ht hn h s
  intro p q hp hq
  by_cases a : p+1 < d
  · exact z _ _ a hq
  by_cases b : q+1 < d
  · rw [evenResponse_swap ht hn h s q p b]
    exact z _ _ b hp
  rw [show p = d-1 by omega,show q = d-1 by omega]
  exact top

/-- Part (a), with the second variable as the distinguished coordinate
in the square identity. Flip the tournament to use square_response. -/
theorem symmetric_phi (hu : Function.Injective u) (ind : Independent u) (ht : Tour T)
    (hn : 2*d ≤ n) (h : Box u B d) (s : ∀ i j, B i j = B j i)
    (z : value u (fun i j => T i j * u j * ((u i + u j) * B i j)^2) = 0) :
    B = 0 := by
  have rev : Tour (Function.swap T) :=
    ⟨fun i j => ht.1 j i,fun i j ne => ht.2 j i ne.symm⟩
  let G := fun i j => (u i + u j) * B i j
  have e : value u (fun i j => Function.swap T i j * u i * G i j^2) = 0 := by
    rw [← z]
    simp only [value,Function.swap,G,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [s j i]; ring
  exact symmetric_square hu ind rev hn h s (fun p q hp hq =>
    square_response hu ind rev e p q (by omega) (by omega))

#print axioms symmetric_phi
#print axioms symmetric_square
#print axioms full_square
end
end Harborth.SixColumn
