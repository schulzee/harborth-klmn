import EvenScalarDeriv
import PoleCoefficientsTransport
namespace Harborth.EvenScalar.Grid.Vertical
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} (G : Grid K (2*a) (2*d+1))

def Independent := ∀ (v : Fin (2*a) → K) (w : Fin (2*d+1) → K),
    ∃ D : Derivation ℤ K K, (∀ i, D (G.s i) = v i) ∧ (∀ i, D (G.u i) = w i)

variable (φ : Mask K (2*a) (2*d+1)) [CharP K 2]

def mom (U : Tri K) (q e h : ℕ) :=
  G.H φ (fun x v y => U x v y * (x^e * v^q * y^h))

def bracket (P : Tri K) (k m l : ℕ) :=
  G.H φ (fun x v y => (x+y) * P x v y * (x^k * v^m * y^l))

def Binary := ∀ p q j, φ p q j ^ 2 = φ p q j

lemma endpoint {n m : ℕ} {w : Fin n → K} (hw : Function.Injective w) (hb : 2*m+1 ≤ n)
    (D : Derivation ℤ K K) (act : ∀ i, D (w i) = lagrangeWeight w i * w i ^ (2*m+1))
    (j : Fin n) (x : K) :
    D (lagrangeWeight w j * x^2) + (if 2*m+1=n then 1 else 0 : K) * (lagrangeWeight w j * x^2) =
      (lagrangeWeight w j * w j^m * x)^2 := by
  rw [D.leibniz,d_sq,d_weight hw hb D act,Nat.cast_add,Nat.cast_mul,
    CharP.cast_eq_zero K 2,Nat.cast_one,zero_mul,zero_add,Nat.add_sub_cancel,
    mul_comm 2 m,pow_mul,smul_zero,zero_add,smul_eq_mul,mul_add,add_assoc]
  rw [show x^2 * ((if m*2+1=n then 1 else 0 : K) * lagrangeWeight w j) =
    (if m*2+1=n then 1 else 0 : K) * (lagrangeWeight w j * x^2) by ring,
    CharTwo.add_self_eq_zero,add_zero]
  ring

theorem derivative (bin : Binary φ) {k m l : ℕ} (hk : k ≤ a) (hm : m ≤ d) (hl : l < a)
    (C D E : Derivation ℤ K K)
    (cx : ∀ i, C (G.s i) = 0) (cu : ∀ i, C (G.u i) = lagrangeWeight G.u i * G.u i ^ (2*m+1))
    (ev : ∀ i, D (G.s i) = lagrangeWeight G.s i * G.s i ^ (2*k))
    (od : ∀ i, E (G.s i) = lagrangeWeight G.s i * G.s i ^ (2*l+1))
    (p q : Fin (2*a)) (j : Fin (2*d+1)) (x : K) :
    let Z := G.wt p q j * φ p q j * ((G.s p + G.s q) * x^2)
    E (D (C Z + (if 2*m+1=2*d+1 then 1 else 0 : K)*Z)) =
    (G.wt p q j * φ p q j * (x * (G.s p^k * G.s q^l + G.s p^l * G.s q^k) * G.u j^m))^2 := by
  dsimp only
  have eq : G.wt p q j * φ p q j * ((G.s p + G.s q) * x^2) =
      lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q) *
        (lagrangeWeight G.u j * (φ p q j * x)^2) := by
    rw [mul_pow (φ p q j),bin]; unfold wt; ring
  have z : C (lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q)) = 0 := by
    rw [C.leibniz,map_add,cx,cx,C.leibniz,d_const G.hs C cx,d_const G.hs C cx]
    simp
  rw [eq,C.leibniz,z,smul_zero,add_zero,smul_eq_mul,
    mul_left_comm (if 2*m+1=2*d+1 then 1 else 0 : K),← mul_add,endpoint G.hu (by omega) C cu,
    d_both G.hs (by omega) (by omega) D E ev od]
  unfold wt
  congr 1
  ring

def Square (P : Tri K) := G.H φ (fun x v y => (x+y) * P x v y ^ 2) = 0

theorem square_sym (ind : Independent G) (bin : Binary φ) {P : Tri K} (h : Square G φ P)
    {k m l : ℕ} (hk : k ≤ a) (hm : m ≤ d) (hl : l < a) :
    mom G φ P m k l = mom G φ P m l k := by
  obtain ⟨C,cx,cu⟩ := ind (fun _ => 0) (fun i => lagrangeWeight G.u i * G.u i ^ (2*m+1))
  obtain ⟨D,ev,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*k)) (fun _ => 0)
  obtain ⟨E,od,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*l+1)) (fun _ => 0)
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← sq_eq_zero_iff]
  have hz := congrArg (fun v => E (D (C v + (if 2*m+1=2*d+1 then 1 else 0 : K)*v))) (show G.H φ _ = 0 from h)
  simp only [H,map_sum,map_zero,mul_zero,add_zero,Finset.mul_sum,← Finset.sum_add_distrib] at hz
  refine Eq.trans ?_ hz
  simp only [mom,H,← Finset.sum_add_distrib, CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [derivative G φ bin hk hm hl C D E cx cu ev od]
  congr 1
  ring

def times (P : Tri K) (b h : ℕ) : Tri K := fun x v y => P x v y * v^b * y^h

theorem shift_sym (ind : Independent G) (bin : Binary φ)
    {P : Tri K} {b h : ℕ} (z : Square G φ (times P b h))
    {k m l : ℕ} (hk : k ≤ a) (hm : m ≤ d) (hl : l ≤ a) :
    mom G φ P (m+b) k (l+h) = mom G φ P (m+b) l (k+h) := by
  have aux (r s : ℕ) : mom G φ P (m+b) r (s+h) = mom G φ (times P b h) m r s := by
    unfold mom times; congr 1; funext x v y; ring
  rw [aux,aux]
  rcases lt_or_eq_of_le hl with t|t
  · exact square_sym G φ ind bin z hk hm t
  rcases lt_or_eq_of_le hk with e|e
  · exact (square_sym G φ ind bin z hl hm e).symm
  rw [t,e]

theorem shift_bracket (ind : Independent G) (bin : Binary φ)
    {P : Tri K} {b h : ℕ} (z : Square G φ (times P b h))
    (z' : Square G φ (times P b (h+1)))
    {k m l : ℕ} (hk : k < a) (hm : m ≤ d) (hl : l ≤ a) :
    bracket G φ P k (m+b) (l+h) = 0 := by
  have h1 := shift_sym G φ ind bin z (k:=k+1) hk hm hl
  have h2 := shift_sym G φ ind bin z' hk.le hm hl
  rw [show k+1+h = k+(h+1) by omega, ← h2] at h1
  suffices bracket G φ P k (m+b) (l+h) =
      mom G φ P (m+b) (k+1) (l+h) + mom G φ P (m+b) k (l+(h+1)) by
    rw [this,h1,CharTwo.add_self_eq_zero]
  simp only [bracket,mom,H,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The row, second column, and second row degree bounds (7). -/
def StripBox (K : Type) [Field K] (a d c : ℕ) : Submodule K (Tri K) :=
  Submodule.span K {W | ∃ e g h : ℕ, e+c ≤ a ∧ g+c+1 ≤ d ∧ h+c+2 ≤ a ∧
    W = fun s v y => s^e * v^g * y^h}

omit [CharP K 2] in
theorem square_input {P : Tri K} {c : ℕ} (box : P ∈ StripBox K a d c) (hc : 2 ≤ c)
    (first : ∀ k q l : ℕ, k+c ≤ a → q < d+c → l+2 ≤ a+c → bracket G φ P k q l = 0)
    {b h : ℕ} (hb : b ≤ c) (hh : h ≤ 1) :
    Square G φ (times P b h) := by
  let T : Tri K →ₗ[K] K := {
    toFun := fun U => G.H φ (fun s v y => (s+y)*P s v y*U s v y*v^(2*b)*y^(2*h))
    map_add' := by intros; simp [H,mul_add,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r U
      simp only [H,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring }
  have le : StripBox K a d c ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,g,t,he,hg,ht,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,← first e (g+2*b) (t+2*h)
      (by omega) (by omega) (by omega)]
    simp only [T,LinearMap.coe_mk,AddHom.coe_mk,bracket]
    congr 1; funext s v y; ring
  have h₀ : T P = 0 := le box
  rw [Square,← h₀]
  simp only [T,LinearMap.coe_mk,AddHom.coe_mk,times]
  congr 1; funext s v y; ring

theorem extend (ind : Independent G) (bin : Binary φ)
    {P : Tri K} {c : ℕ} (hc : 2 ≤ c) (box : P ∈ StripBox K a d c)
    (first : ∀ k q l : ℕ, k+c ≤ a → q < d+c → l+2 ≤ a+c → bracket G φ P k q l = 0)
    {k q l : ℕ} (hk : k+2 ≤ a) (hq : q ≤ d+c) (hl : l < a) :
    bracket G φ P k q l = 0 := by
  have z := shift_bracket G φ ind bin
    (square_input G φ box hc first (b:=q-d) (h:=0) (by omega) (by omega))
    (square_input G φ box hc first (by omega) (by omega))
    (k:=k) (m:=min q d) (l:=l) (by omega) (by omega) (by omega)
  rwa [show min q d+(q-d) = q by omega] at z

#print axioms extend
end
end Harborth.EvenScalar.Grid.Vertical
