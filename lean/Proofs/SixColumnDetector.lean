import SixColumnSquare
namespace Harborth.SixColumn
open Harborth.EvenScalar Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n d : ℕ} {u : Fin n → K} {B T : Sq n K}

def response (u : Fin n → K) (T B : Sq n K) (p q : ℕ) :=
  MM u (wt u) (fun i j => T i j * B i j) p q

lemma square_response (hu : Function.Injective u) (ind : Independent u) (ht : Tour T)
    (z : value u (fun i j => T i j * u i * B i j ^ 2) = 0)
    (p q : ℕ) (hp : 2*p ≤ n) (hq : 2*q+1 < n) : response u T B p q = 0 := by
  obtain ⟨D,hD⟩ := ind (fun i => wt u i * u i ^ (2*p))
  obtain ⟨E,hE⟩ := ind (fun i => wt u i * u i ^ (2*q+1))
  have e := congrArg (fun x => E (D x)) z
  simp only [value,Finset.mul_sum,map_sum,map_zero] at e
  rw [← sq_eq_zero_iff,← e]
  simp only [response,MM,M,Finset.mul_sum,Finset.sum_mul,CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show wt u i * (wt u j * (T i j * u i * B i j ^ 2)) =
    wt u i * wt u j * u i * (T i j * B i j)^2 by rw [mul_pow,ht.1]; ring,
    d_even hu hp D hD,d_odd hu hq E hE]
  unfold wt
  ring

omit [CharP K 2] in
lemma test_box (hu : Function.Injective u) {G : Sq n K} (h : Box u G d)
    (z : ∀ p q, p < d → q < d → response u T B p q = 0) :
    value u (fun i j => G i j * (T i j * B i j)) = 0 := by
  simpa only [value,mul_assoc] using dual2 hu h (T := fun i j => T i j * B i j) z

omit [CharP K 2] in
lemma times_x {G : Sq n K} (h : Box u G d) :
    Box u (fun i j => u i * G i j) (d+1) := by
  constructor
  · intro i k hk
    convert congrArg (fun v => u i * v) (h.1 i k (by omega)) using 1
    · simp only [M,Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
  · intro j k hk
    rw [← h.2 j (k+1) (by omega)]
    simp only [M,pow_succ]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem interior_square (hu : Function.Injective u) (ind : Independent u) (ht : Tour T)
    (hn : 2*d < n) (h : Box u B (d+1)) (s : Alt B)
    (z : ∀ p q, p < d → q < d → response u T B p q = 0) : B = 0 := by
  induction d generalizing B with
  | zero =>
    obtain ⟨G,div,hg,_⟩ := divide_box hu hn h s
    funext i j
    have e := M_inj hu (lagrangeWeight_ne_zero hu) (v := G i)
      (fun k hk => hg.1 i k hk) j
    simp [div i j,e]
  | succ d ih =>
    obtain ⟨G,div,hg,sg⟩ := divide_box hu hn h s
    have gd : Alt G := by
      refine ⟨sg,diagonal_square hu ind ht hn hg sg ?_⟩
      rw [← test_box hu hg z]
      congr 1
      funext i j
      rw [div i j]
      ring
    obtain ⟨P,dp,hp,_⟩ := divide_box hu (by omega) hg gd
    have e : value u (fun i j => T i j * u i * G i j ^ 2) = 0 := by
      rw [← test_box hu (times_x hp) z]
      congr 1
      funext i j
      rw [div i j,dp i j]
      ring
    have gz := ih (by omega) hg gd (fun p q p' q' =>
      square_response hu ind ht e p q (by omega) (by omega))
    funext i j
    rw [div i j,gz]
    simp
#print axioms interior_square
end
end Harborth.SixColumn
