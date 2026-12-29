import TwoEven47InjectInduct
import TwoEven47InjectCore
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}
theorem mirror {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (i : ℕ)
    (h : ∀ j k, j+k+1 = 2*i → f j = f k) :
    ∑ j ∈ range (2*i), f j = 0 := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,sum_range_succ,sum_range_succ',
      ih (fun n => f (n+1)) (by intros; apply h; omega),
      zero_add,h 0 (2*i+1) (by omega),CharTwo.add_self_eq_zero]

theorem center_sum {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (i : ℕ)
    (h : ∀ j k, j+k = 2*i → f j = f k) :
    ∑ j ∈ range (2*i+1), f j = f i := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,sum_range_succ,sum_range_succ',
      ih (fun n => f (n+1)) (by intros; apply h; omega),
      add_assoc,h 0 (2*i+2) (by omega),CharTwo.add_self_eq_zero,add_zero]

def pair (S : Tail a b) (j k : ℕ) :=
  S.r j * S.r k

theorem pair_swap (S : Tail a b) (j k : ℕ) : pair S j k = pair S k j := by
  unfold pair; ring

theorem conv (S : Tail a b) (i : ℕ) :
    ∑ j ∈ range (2*i), (pair S (j+1) (2*i-(j+1)) + v * pair S (j+1) (2*i-j)) =
      pair S i i + pair S 0 (2*i) := by
  have h := center_sum (fun k => pair S k (2*i-k)) i (by
    intro j k e; rw [show 2*i-j = k by omega,show 2*i-k = j by omega,pair_swap])
  rw [sum_range_succ',Nat.sub_zero,show 2*i-i=i by omega] at h
  rw [sum_add_distrib,mirror (fun j => v * pair S (j+1) (2*i-j)) i (by
    intro j k e; rw [show 2*i-j=k+1 by omega,show 2*i-k=j+1 by omega,pair_swap]),add_zero]
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero]


theorem M_mul_span {P : Pred} (hf : f ∈ span a b P) (g : Poly a b)
    (h : ∀ x y s t, P x y s t → M G (g * mono x y s t) = 0) : M G (g * f) = 0 := by
  induction hf using Submodule.span_induction with
  | mem _ m => obtain ⟨x,y,s,t,k,rfl⟩ := m; exact h x y s t k
  | zero => simp
  | add _ _ _ _ h k => rw [mul_add,map_add,h,k,zero_add]
  | smul c _ _ k => rw [mul_smul_comm,map_smul,k,smul_zero]

def L (u w : ℕ) : Poly a b := mono (2*u) (2*w) 0 1

theorem direct (H : Regular G S) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    M G (xi * L u w * (S.r i ^ 2)) = M G (xi * L u w * S.r (2*i) * S.r 0) := by
  have k : M G (xi * L u w * (pair S i i + pair S 0 (2*i))) = 0 := by
    rw [← conv,mul_sum,map_sum]
    apply sum_eq_zero
    intro j hj
    have l := mem_range.mp hj
    let n := 2*i-(j+1)
    rw [show 2*i-j=n+1 by unfold n; omega]
    change M G (xi * L u w * (pair S (j+1) n + _)) = _
    rw [show xi * L u w * (pair S (j+1) n + v * pair S (j+1) (n+1)) =
      xi * S.r (j+1) * L u w * S.e n from by
        unfold pair; rw [S.recurs n]; ring_nf; simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]]
    apply M_mul_span (H.size n)
    intro x y s t h
    rw [mul_assoc (xi * _), L,mono_mul]
    apply kill ⟨j+1,_,_,_,_⟩
    unfold dim n at h
    simp only [high,Index.ok,box,Index.D,Index.n]; omega
  rw [mul_add,map_add,CharTwo.add_eq_zero] at k
  rw [sq]
  exact k.trans (by unfold pair; congr 1; ring)

#print axioms direct
end
end Harborth.TwoEven47.Inject
