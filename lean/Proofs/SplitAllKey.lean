import SplitAllPeak
import BundleAllTransfer
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.EvenScalar.Grid Harborth.SplitAll
open OrderOne.Shift BundleAll Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m n N M a b p : ℕ}
  {J : Array4 K m n} {h : I m}
set_option maxHeartbeats 2500000

lemma leading {x : Fin N → K} (hx : Function.Injective x) (top : Peak J h)
    (y u v : K) (k : ℕ) (hk : k+h.val+2 ≤ N) :
    ∑ i, lagrangeWeight x i * x i^k * (x i+y) * val J (x i) y u v =
      if k+h.val+2 = N then face J h u y v else 0 := by
  simp only [expand,series,mul_sum]
  rw [sum_comm]
  have term (t : I m) : (∑ i, lagrangeWeight x i * x i^k * (x i+y) *
      (face J t u y v * x i^t.val)) =
      if k+t.val+2 = N then face J t u y v else 0 := by
    by_cases e : t.val ≤ h.val
    · have z := PoleCoefficients.difference_sum hx y k t.val (by omega)
      simp only [CharTwo.sub_eq_add] at z
      trans (∑ i, lagrangeWeight x i * x i ^ k * (x i + y) * x i ^ t.val) * face J t u y v
      · rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      rw [z]; split <;> simp
    have zero (j s l) : J t j s l = 0 := by by_contra nz; exact e (top.top _ _ _ _ nz)
    simp [face_sum,zero]
  change (∑ t, ∑ i, lagrangeWeight x i * x i ^ k * (x i + y) *
    (face J t u y v * x i ^ t.val)) = _
  rw [sum_eq_single_of_mem h (mem_univ _),term]
  intro t _ ne
  rw [term]
  split
  · have zero (j s l) : J t j s l = 0 := by by_contra nz; have := top.top _ _ _ _ nz; apply ne; apply Fin.ext; omega
    simp [face_sum,zero]
  rfl

def key (D : Data K N M) (r : Fin N) (t : Fin M) (J : Array4 K m n) (k l f g : ℕ) :=
  D.quad (lift D.matrix (root r t))
    (fun u s v y => (u+v)*(s+y)*val J s y u v*u^f*v^g*s^k*y^l)

omit [CharP K 2] in
lemma key_swap (D : Data K N M) (r : Fin N) (t : Fin M) (J : Array4 K m n) (k l f g : ℕ) :
    key D.transpose t r (switch J) f g k l = key D r t J k l f g := by
  simp only [key,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,lift_root,swap_val]
  rw [Tri.interchange]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  have eq (p i q j) : D.transpose.matrix i r j q - D.transpose.matrix t r j q +
      D.transpose.matrix t p j q = D.matrix p t q j - D.matrix r t q j + D.matrix r i q j := by
    change D.matrix r i q j - D.matrix r t q j + D.matrix p t q j = _
    ring
  rw [eq]
  simp only [Data.transpose]
  ac_rfl

lemma key_top (D : Data K N M) (r : Fin N) (t : Fin M) (top : Peak J h)
    {w : I n} (opp : Peak (switch J) w)
    (k l f g : ℕ) (hk : k+h.val+2 = N) (hf : f+w.val+2 < M) :
    key D r t J k l f g = ∑ q, lagrangeWeight D.x q * D.x q ^ l *
      localTest D.u (fun i j => D.matrix r i q j) (fun u v => face J h u (D.x q) v) f g := by
  have sp (p i q j) : lift D.matrix (root r t) p i q j =
      D.matrix r i q j + (D.matrix p t q j - D.matrix r t q j) := by
    rw [lift_root]; ring
  simp only [key,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,sp,
    show ∀ a b c d : K, a*(b+c)*d=a*b*d+a*c*d by intros; ring,sum_add_distrib]
  have outer (q i j) := leading D.hx top (D.x q) (D.u i) (D.u j) k hk.le
  have inner (p q j) := leading D.hu opp (D.u j) (D.x p) (D.x q) f hf.le
  simp only [hk,if_true] at outer
  simp only [hf.ne,if_false,swap_val] at inner
  rw [← add_zero (∑ q, lagrangeWeight D.x q * D.x q ^ l * _)]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    simp only [localTest,tested,← outer,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  let c := lagrangeWeight D.x p * lagrangeWeight D.x q * lagrangeWeight D.u j *
    (D.matrix p t q j - D.matrix r t q j) * (D.x p+D.x q)*D.u j^g*D.x p^k*D.x q^l
  rw [← mul_zero c,← inner p q j,mul_sum]
  exact sum_congr rfl fun i _ => by unfold c; ring

#print axioms key_top
end
end Harborth.EvenStage.Cluster
