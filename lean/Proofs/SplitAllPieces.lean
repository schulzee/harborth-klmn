import SplitAllPrepare
/-! Separate the horizontal and vertical terms before either one vanishes. -/
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.EvenScalar.Grid Harborth.SplitAll
open OrderOne.Shift BundleAll Finset
noncomputable section
variable {K : Type} [Field K] {m n N M : ℕ} {J : Array4 K m n} {h : I m}
set_option maxHeartbeats 2200000

def momentStrip (D : Data K N M) (J : Array4 K m n) (k : ℕ) (u y v : K) :=
  ∑ i, lagrangeWeight D.x i * D.x i^k * (D.x i+y) * val J (D.x i) y u v

def piece (D : Data K N M) (T : Fin N → Fin M → Fin M → K)
    (J : Array4 K m n) (k l f g : ℕ) :=
  ∑ q, lagrangeWeight D.x q * D.x q ^ l *
    localTest D.u (T q) (fun u v => momentStrip D J k u (D.x q) v) f g

def baseMask (D : Data K N M) (r : Fin N) := fun q i j => D.matrix r i q j
def diff (D : Data K N M) (r : Fin N) (t : Fin M) :=
  fun q i j => D.matrix r i q j - D.matrix r t q j

lemma pieces (D : Data K N M) (r : Fin N) (t : Fin M) (J : Array4 K m n) (k l f g : ℕ) :
    key D r t J k l f g = piece D (baseMask D r) J k l f g +
      piece D.transpose (diff D.transpose t r) (switch J) f g k l := by
  have sp (p i q j) : lift D.matrix (root r t) p i q j =
      D.matrix r i q j + (D.matrix p t q j - D.matrix r t q j) := by
    rw [lift_root]; ring
  simp only [key,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,sp,
    show ∀ a b c d : K, a*(b+c)*d=a*b*d+a*c*d by intros; ring,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    simp only [localTest,tested,baseMask,momentStrip,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
  have de (j p q) : diff D.transpose t r j p q = D.matrix p t q j - D.matrix r t q j := rfl
  simp only [piece,localTest,tested,de,momentStrip,mul_sum,sum_mul,swap_val]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    simp only [Data.transpose]
    ring

variable [CharP K 2]
lemma piece_zero (D : Data K N M) (T : Fin N → Fin M → Fin M → K)
    (top : Peak J h) (k l f g : ℕ) (hk : k+h.val+2 < N) :
    piece D T J k l f g = 0 := by
  have z (u y v) : momentStrip D J k u y v = 0 := by
    rw [momentStrip,leading D.hx top _ _ _ k hk.le, if_neg hk.ne]
  simp [piece,z,localTest,tested]

lemma piece_top (D : Data K N M) (T : Fin N → Fin M → Fin M → K)
    (top : Peak J h) (k l f g : ℕ) (hk : k+h.val+2 = N) :
    piece D T J k l f g = ∑ q, lagrangeWeight D.x q * D.x q ^ l *
      localTest D.u (T q) (fun u v => face J h u (D.x q) v) f g := by
  have z (u y v) : momentStrip D J k u y v = face J h u y v := by
    rw [momentStrip,leading D.hx top _ _ _ k hk.le, if_pos hk]
  simp only [piece,z]

#print axioms pieces
end
end Harborth.EvenStage.Cluster
