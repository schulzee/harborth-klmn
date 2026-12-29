import EvenStageField

/-! The path argument of #202, Lemma 1. A path to each vertex
chooses a chain with the required boundary. No connectivity or ordering
assumption on the auxiliary paths is used. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Polynomial
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}
abbrev EdgeVec (K : Type) (m n : ℕ) := Fin m → Fin n → K
abbrev Pairing (K : Type) (m n : ℕ) := Fin m → Fin n → EdgeVec K m n
def cyclic (A : EdgeVec K m n) : Prop :=
  (∀ p, ∑ i, A p i = 0) ∧ ∀ i, ∑ p, A p i = 0

def bil (B : Pairing K m n) (A C : EdgeVec K m n) :=
  ∑ p, ∑ i, A p i * ∑ q, ∑ j, B p i q j * C q j
def orthogonal (B : Pairing K m n) : Prop :=
  ∀ A C, cyclic A → cyclic C → bil B A C = 0

def unit (p : Fin m) (i : Fin n) : EdgeVec K m n :=
  fun q j => if q = p ∧ j = i then 1 else 0

def Path (P : Pairing K m n) : Prop :=
  (∃ (s : Fin m → EdgeVec K m n) (u : Fin n → EdgeVec K m n),
    ∀ p i q j, P p i q j = s p q j + u i q j) ∧
  ∀ p i, cyclic (unit p i - P p i)

def lift (B P : Pairing K m n) : Pairing K m n :=
  fun p i q j => ∑ r, ∑ t, P p i r t * B r t q j

lemma unit_bil (B : Pairing K m n) (C : EdgeVec K m n) (p : Fin m) (i : Fin n) :
    bil B (unit p i) C = ∑ q, ∑ j, B p i q j * C q j := by
  simp [bil,unit,ite_mul,ite_and,Finset.sum_ite_irrel]

lemma lift_right {B P : Pairing K m n} (ho : orthogonal B) (hp : Path P)
    (A C : EdgeVec K m n) (hc : cyclic C) :
    bil (lift B P) A C = bil B A C := by
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  have h := ho _ C (hp.2 p i) hc
  have h' : bil B (unit p i) C - bil B (P p i) C = 0 := by
    simpa only [bil,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using h
  rw [unit_bil] at h'
  rw [sub_eq_zero.mp h']
  congr 1
  simp only [lift,bil,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm_cycle]

lemma lift_left {B P : Pairing K m n} (hp : Path P)
    (A C : EdgeVec K m n) (ha : cyclic A) :
    bil (lift B P) A C = 0 := by
  obtain ⟨s,u,h⟩ := hp.1
  have f (p i q j) : lift B P p i q j =
      (∑ r, ∑ t, s p r t * B r t q j) + (∑ r, ∑ t, u i r t * B r t q j) := by
    simp only [lift,h,add_mul,Finset.sum_add_distrib]
  simp only [bil,f,add_mul,Finset.sum_add_distrib,mul_add]
  apply add_eq_zero_iff_eq_neg.mpr
  simp only [← Finset.sum_mul,ha.1,zero_mul,Finset.sum_const_zero]
  symm
  rw [neg_eq_zero,Finset.sum_comm]
  simp only [← Finset.sum_mul,ha.2,zero_mul,Finset.sum_const_zero]

def mon (x : Fin m → K) (u : Fin n → K) (f e : ℕ) : EdgeVec K m n :=
  fun p i => (lagrangeWeight x p * x p ^ e) * (lagrangeWeight u i * u i ^ f)

lemma mon_cyclic {x : Fin m → K} {u : Fin n → K}
    (hx : Function.Injective x) (hu : Function.Injective u)
    {f e : ℕ} (hf : f+2 ≤ n) (he : e+2 ≤ m) : cyclic (mon x u f e) := by
  have z {r : ℕ} {y : Fin r → K} (hy : Function.Injective y) {k} (hk : k+2 ≤ r) :
      ∑ i, lagrangeWeight y i * y i ^ k = 0 := by
    simpa using sum_lagrange_eq_zero hy (by omega) (P := X ^ k)
      (by rw [natDegree_X_pow]; omega)
  constructor
  · intro p; simp only [mon,← Finset.mul_sum,z hu hf,mul_zero]
  · intro i; simp only [mon,← Finset.sum_mul,z hx he,zero_mul]

lemma low_slot {f e g h : ℕ}
    (h1 : f+g+3 ≤ 2*n) (h2 : e+h+3 ≤ 2*m)
    (h3 : f+h+3 ≤ n+m) (h4 : e+g+3 ≤ n+m) :
    (f+2 ≤ n ∧ e+2 ≤ m) ∨ (g+2 ≤ n ∧ h+2 ≤ m) := by omega

namespace Data
variable (D : Data K m n)

def prodTest (B : Pairing K m n) (f e g h : ℕ) :=
  bil B (mon D.x D.u f e) (mon D.x D.u g h)

lemma prod_path {B P Q : Pairing K m n} (ho : orthogonal B) (hp : Path P) (hq : Path Q)
    {f e g h : ℕ} (h1 : f+g+3 ≤ 2*n) (h2 : e+h+3 ≤ 2*m)
    (h3 : f+h+3 ≤ n+m) (h4 : e+g+3 ≤ n+m) :
    D.prodTest (EvenStage.lift B P) f e g h = D.prodTest (EvenStage.lift B Q) f e g h := by
  unfold prodTest
  rcases low_slot h1 h2 h3 h4 with ⟨u,v⟩|⟨u,v⟩
  · rw [lift_left hp _ _ (mon_cyclic D.hx D.hu u v),
      lift_left hq _ _ (mon_cyclic D.hx D.hu u v)]
  · rw [lift_right ho hp _ _ (mon_cyclic D.hx D.hu u v),
      lift_right ho hq _ _ (mon_cyclic D.hx D.hu u v)]

def zwTest (B : Pairing K m n) (f e g h : ℕ) :=
  D.prodTest B (f+1) (e+1) g h - D.prodTest B (f+1) e g (h+1) -
  D.prodTest B f (e+1) (g+1) h + D.prodTest B f e (g+1) (h+1)

lemma zw_path {B P Q : Pairing K m n} (ho : orthogonal B) (hp : Path P) (hq : Path Q)
    {f e g h : ℕ} (h1 : f+g+4 ≤ 2*n) (h2 : e+h+4 ≤ 2*m)
    (h3 : f+h+5 ≤ n+m) (h4 : e+g+5 ≤ n+m) :
    D.zwTest (EvenStage.lift B P) f e g h = D.zwTest (EvenStage.lift B Q) f e g h := by
  unfold zwTest
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_ <;> apply D.prod_path ho hp hq <;> omega

lemma zw_expand (B : Pairing K m n) (f e g h : ℕ) :
    D.zwTest B f e g h = ∑ p, ∑ q, ∑ i, ∑ j,
      (lagrangeWeight D.x p * D.x p ^ e) * (lagrangeWeight D.x q * D.x q ^ h) *
      (lagrangeWeight D.u i * lagrangeWeight D.u j * B p i q j *
       (D.u i - D.u j) * (D.x p - D.x q) * D.u i ^ f * D.u j ^ g) := by
  simp only [zwTest,prodTest,bil,mon,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

def replaceLift (B : Pairing K m n) : Data K m n := { D with lift := B }

private lemma shuffle {ι : Type} [Fintype ι]
    (w : Fin m → Fin m → Fin n → Fin n → ι → K) :
    (∑ p, ∑ q, ∑ i, ∑ j, ∑ t, w p q i j t) =
    ∑ t, ∑ p, ∑ q, ∑ i, ∑ j, w p q i j t := by
  have h (p q) : (∑ i, ∑ j, ∑ t, w p q i j t) =
      ∑ t, ∑ i, ∑ j, w p q i j t := Finset.sum_comm_cycle
  simp_rw [h]
  rw [Finset.sum_comm_cycle]

set_option maxHeartbeats 1000000 in
lemma key_expand (B : Pairing K m n) (J : Coeff K a d L) (r t k l : ℕ) :
    (D.replaceLift B).key J r t k l = ∑ w, J w *
       (D.zwTest B (r+w.val.1.1) (k+w.val.1.2) (t+w.val.2.1) (l+w.val.2.2) -
        D.zwTest B (r+w.val.2.1) (k+w.val.2.2) (t+w.val.1.1) (l+w.val.1.2)) := by
  simp only [key,replaceLift,moment,strip,eval,zw_expand,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [shuffle]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [alt,term,pow_add]
  ring

theorem key_path (b : ℕ) (D : Data K (2*a+b) (2*d))
    {B P Q : Pairing K (2*a+b) (2*d)} (ho : orthogonal B) (hp : Path P) (hq : Path Q)
    (J : Coeff K a d L) {c r t k l : ℕ}
    (hr : r+c < d) (ht : t < d+c) (hk : k+c < a+b) (hl : l < a+b+c) :
    (D.replaceLift (EvenStage.lift B P)).key J r t k l =
    (D.replaceLift (EvenStage.lift B Q)).key J r t k l := by
  rw [key_expand,key_expand]
  refine Finset.sum_congr rfl fun w _ => congrArg (J w * ·) (congrArg₂ (· - ·) ?_ ?_)
  all_goals
    have hw := w.property
    simp only [orig,caps] at hw
    apply D.zw_path ho hp hq <;> omega

theorem space_path (b : ℕ) (D : Data K (2*a+b) (2*d))
    {B P Q : Pairing K (2*a+b) (2*d)} (ho : orthogonal B) (hp : Path P) (hq : Path Q) :
    (D.replaceLift (EvenStage.lift B P)).space a d L b =
    (D.replaceLift (EvenStage.lift B Q)).space a d L b := by
  ext J
  constructor
  · rintro ⟨x,y⟩
    refine ⟨x,fun c h r t k l u v w z => ?_⟩
    rw [← key_path b D ho hp hq J u v w z]
    exact y c h r t k l u v w z
  · rintro ⟨x,y⟩
    refine ⟨x,fun c h r t k l u v w z => ?_⟩
    rw [key_path b D ho hp hq J u v w z]
    exact y c h r t k l u v w z

#print axioms key_path
#print axioms space_path
end Data
end
end Harborth.EvenStage
