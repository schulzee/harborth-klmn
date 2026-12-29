import SplitAllBoundary
namespace Harborth.BasePaper.Spoke.Convex
open Harborth.Paper1 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}

variable (u : Fin (2*a+1) → K) (t : Fin (2*d) → K)
    (R : Pairing K (2*a+1) (2*d)) (J : Extract.Box K c n)

lemma contract_wide (hu : Function.Injective u) (ht : Function.Injective t)
    (adj : Adjacency R) (kill : ∀ A B, cyclic B → bil R A B = 0) (caps : Caps a d J)
    (p q r s : ℕ) (hpq : p+q ≤ 2*a+1) (hrs : r+s+2 ≤ 2*d)
    (hrq : r+q ≤ a+d) (hsp : s+p ≤ a+d) :
    contract R (tab u t J p q r s) = 0 := by
  have mono (f e g h : ℕ) (h1 : f+g+3 ≤ 2*(2*d)) (h2 : e+h+3 ≤ 2*(2*a+1))
      (h3 : f+h+3 ≤ 2*d+(2*a+1)) (h4 : e+g+3 ≤ 2*d+(2*a+1)) :
      contract R (tensor (mon u t f e) (mon u t g h)) = 0 := by
    rw [pair_tensor]
    rcases low_slot h1 h2 h3 h4 with ⟨b,l⟩|⟨b,l⟩
    · have cy := mon_cyclic hu ht b l
      rw [← flip_cycle adj _ _ cy]
      exact kill _ _ cy
    exact kill _ _ (mon_cyclic hu ht b l)
  rw [tab_sum]
  simp only [map_sum,map_smul,smul_eq_mul,map_add]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ =>
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases nz : J x y i j = 0
  · rw [nz,zero_mul]
  obtain ⟨hxy,hij,hx,hy⟩ := caps x y i j nz
  rw [mono _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      mono (r+x.val) _ _ _ (by omega) (by omega) (by omega) (by omega),add_zero,mul_zero]

#print axioms contract_wide
end
end Harborth.BasePaper.Spoke.Convex

namespace Harborth.SplitAll.Loss
open Harborth.Paper1 Harborth.EvenStage Harborth.BasePaper.Spoke Harborth.BasePaper.Spoke.Convex Finset
noncomputable section
variable {K I : Type} [Field K] [Fintype I] {a d c n : ℕ}
set_option maxHeartbeats 1800000

def wtSum (W R S U V : I → K) (A B : Finset K) (p q r s : ℕ) :=
  ∑ i, W i * R i^p * S i^q * U i^r * V i^s *
    (∏ x ∈ A, (R i+S i+x)) * (∏ x ∈ B, (U i+V i+x))

lemma factors (W R S U V : I → K)
    (off : ∀ p q r s, p+q ≤ 2*a → r+s+2 ≤ 2*d → p+q+r+s+1 ≤ a+d →
      wtSum W R S U V ∅ ∅ p q r s = 0)
    (A B : Finset K) (p q r s : ℕ) (ha : p+q+A.card ≤ 2*a)
    (hd : r+s+B.card+2 ≤ 2*d) (hm : p+q+r+s+A.card+B.card+1 ≤ a+d) :
    wtSum W R S U V A B p q r s = 0 := by
  classical
  induction A using Finset.induction_on generalizing p q with
  | empty =>
    induction B using Finset.induction_on generalizing r s with
    | empty => exact off _ _ _ _ (by omega) (by omega) (by omega)
    | @insert x B nx ih =>
      rw [card_insert_of_notMem nx] at hd hm
      calc
        _ = wtSum W R S U V ∅ B p q (r+1) s + wtSum W R S U V ∅ B p q r (s+1) +
            x * wtSum W R S U V ∅ B p q r s := by
          simp only [wtSum,prod_insert nx,mul_sum,← sum_add_distrib,pow_succ]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [ih _ _ (by omega) (by omega),ih _ _ (by omega) (by omega),
          ih _ _ (by omega) (by omega)];ring
  | @insert x A nx ih =>
    rw [card_insert_of_notMem nx] at ha hm
    calc
      _ = wtSum W R S U V A B (p+1) q r s + wtSum W R S U V A B p (q+1) r s +
          x * wtSum W R S U V A B p q r s := by
        simp only [wtSum,prod_insert nx,mul_sum,← sum_add_distrib,pow_succ]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [ih _ _ (by omega) (by omega),ih _ _ (by omega) (by omega),
        ih _ _ (by omega) (by omega)];ring

variable [CharP K 2]

lemma isolate (W R S U V : I → K)
    (off : ∀ p q r s, p+q ≤ 2*a → r+s+2 ≤ 2*d → p+q+r+s+1 ≤ a+d →
      wtSum W R S U V ∅ ∅ p q r s = 0)
    (i j : I) (dr : R i ≠ R j) (dc : U i ≠ U j)
    (A B : Finset K) (ha : A.card ≤ 2*a) (hd : B.card+2 ≤ 2*d) (hm : A.card+B.card+2 ≤ a+d)
    (na : R i + S i ∉ A) (nb : U i + V i ∉ B)
    (cover : ∀ z, z ≠ i → z ≠ j → W z ≠ 0 → R z + S z ∈ A ∨ U z + V z ∈ B) :
    W i = 0 := by
  classical
  let F (z : I) := W z * (∏ x ∈ A, (R z + S z + x)) * ∏ x ∈ B, (U z + V z + x)
  have cut (p r : ℕ) (hp : p+A.card ≤ 2*a) (hr : r+B.card+2 ≤ 2*d) (hpr : p+r ≤ 1) :
      F i * R i^p * U i^r + F j * R j^p * U j^r = 0 := by
    have e := factors W R S U V off A B p 0 r 0 (by omega) (by omega) (by omega)
    unfold wtSum at e
    rw [← sum_subset (subset_univ ({i,j} : Finset I)),sum_pair (fun h => dr (congrArg R h))] at e
    · simpa only [F,pow_zero,mul_one,mul_comm,mul_left_comm,mul_assoc] using e
    intro z _ out
    simp only [mem_insert,mem_singleton,not_or] at out
    by_cases wz : W z = 0
    · simp [wz]
    rcases cover z out.1 out.2 wz with h|h
    · rw [prod_eq_zero h (CharTwo.add_self_eq_zero _),mul_zero,zero_mul]
    rw [prod_eq_zero h (CharTwo.add_self_eq_zero _),mul_zero]
  have e := cut 0 0 (by omega) (by omega) (by omega)
  simp only [pow_zero,mul_one] at e
  have z : F i = 0 := by
    by_cases h : A.card < 2*a
    · have t := cut 1 0 (by omega) (by omega) (by omega)
      simp only [pow_one,pow_zero,mul_one] at t
      apply (mul_eq_zero.mp (show F i * (R i-R j) = 0 by linear_combination t - R j * e)).resolve_right
      exact sub_ne_zero.mpr dr
    have t := cut 0 1 (by omega) (by omega) (by omega)
    simp only [pow_one,pow_zero,mul_one] at t
    apply (mul_eq_zero.mp (show F i * (U i-U j) = 0 by linear_combination t - U j * e)).resolve_right
    exact sub_ne_zero.mpr dc
  have nz {x : K} {T : Finset K} (h : x ∉ T) : (∏ y ∈ T, (x+y)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro y hy e
    rw [← CharTwo.sub_eq_add,sub_eq_zero] at e
    exact h (e.symm ▸ hy)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (nz nb))).resolve_right (nz na)
#print axioms isolate
end
end Harborth.SplitAll.Loss
