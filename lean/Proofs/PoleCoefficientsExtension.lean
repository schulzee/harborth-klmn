import EvenScalarDeriv
import PoleCoefficientsTransport
namespace Harborth.EvenScalar.Grid.Odd
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} (G : Grid K (2*a+1) (2*d))

def Independent := ∀ (v : Fin (2*a+1) → K) (w : Fin (2*d) → K),
    ∃ D : Derivation ℤ K K, (∀ i, D (G.s i) = v i) ∧ (∀ i, D (G.u i) = w i)

variable (φ : Mask K (2*a+1) (2*d)) [CharP K 2]

def mom (U : Tri K) (q e h : ℕ) :=
  G.H φ (fun x v y => U x v y * (x^e * v^q * y^h))

def bracket (P : Tri K) (k m l : ℕ) :=
  G.H φ (fun x v y => (x+y) * P x v y * (x^k * v^m * y^l))

def Binary := ∀ p q j, φ p q j ^ 2 = φ p q j

theorem derivative (bin : Binary φ) {k m l : ℕ} (hk : k ≤ a) (hm : m < d) (hl : l < a)
    (C D E : Derivation ℤ K K)
    (cx : ∀ i, C (G.s i) = 0) (cu : ∀ i, C (G.u i) = lagrangeWeight G.u i * G.u i ^ (2*m+1))
    (ev : ∀ i, D (G.s i) = lagrangeWeight G.s i * G.s i ^ (2*k))
    (od : ∀ i, E (G.s i) = lagrangeWeight G.s i * G.s i ^ (2*l+1))
    (p q : Fin (2*a+1)) (j : Fin (2*d)) (x : K) :
    E (D (C (G.wt p q j * φ p q j * ((G.s p + G.s q) * x^2)))) =
    (G.wt p q j * φ p q j * (x * (G.s p^k * G.s q^l + G.s p^l * G.s q^k) * G.u j^m))^2 := by
  have eq : G.wt p q j * φ p q j * ((G.s p + G.s q) * x^2) =
      lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q) *
        (lagrangeWeight G.u j * (φ p q j * x)^2) := by
    rw [mul_pow (φ p q j),bin]; unfold wt; ring
  have z : C (lagrangeWeight G.s p * lagrangeWeight G.s q * (G.s p + G.s q)) = 0 := by
    rw [C.leibniz,map_add,cx,cx,C.leibniz,d_const G.hs C cx,d_const G.hs C cx]
    simp
  rw [eq,C.leibniz,z,smul_zero,add_zero,smul_eq_mul,d_odd G.hu (by omega) C cu,
    d_both G.hs (by omega) (by omega) D E ev od]
  unfold wt
  congr 1
  ring

def Square (P : Tri K) := G.H φ (fun x v y => (x+y) * P x v y ^ 2) = 0

theorem square_sym (ind : Independent G) (bin : Binary φ) {P : Tri K} (h : Square G φ P)
    {k m l : ℕ} (hk : k ≤ a) (hm : m < d) (hl : l < a) :
    mom G φ P m k l = mom G φ P m l k := by
  obtain ⟨C,cx,cu⟩ := ind (fun _ => 0) (fun i => lagrangeWeight G.u i * G.u i ^ (2*m+1))
  obtain ⟨D,ev,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*k)) (fun _ => 0)
  obtain ⟨E,od,_⟩ := ind (fun i => lagrangeWeight G.s i * G.s i ^ (2*l+1)) (fun _ => 0)
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← sq_eq_zero_iff]
  have hz := congrArg (fun v => E (D (C v))) (show G.H φ _ = 0 from h)
  simp only [H,map_sum,map_zero] at hz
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
    {k m l : ℕ} (hk : k ≤ a) (hm : m < d) (hl : l ≤ a) :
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
    {k m l : ℕ} (hk : k < a) (hm : m < d) (hl : l ≤ a) :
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
theorem square_input {P : Tri K} {c : ℕ} (box : P ∈ StripBox K a d c)
    (first : ∀ k q l : ℕ, k+c ≤ a → q < d+c → l ≤ a+c → bracket G φ P k q l = 0)
    {b h : ℕ} (hb : b ≤ c) (hh : h ≤ c+1) :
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

/-- Extension from the available first powers to (9). -/
theorem extend (ind : Independent G) (bin : Binary φ)
    {P : Tri K} {c : ℕ} (hd : 1 ≤ d) (box : P ∈ StripBox K a d c)
    (first : ∀ k q l : ℕ, k+c ≤ a → q < d+c → l ≤ a+c → bracket G φ P k q l = 0)
    {k q l : ℕ} (hk : k+2 ≤ a) (hq : q < d+c) (hl : l ≤ a+c) :
    bracket G φ P k q l = 0 := by
  have h0 {h : ℕ} (hh : h ≤ c+1) := square_input G φ box first (b:=q-(d-1)) (by omega) hh
  have hz := shift_bracket G φ ind bin (h0 (h:=l-a) (by omega)) (h0 (by omega))
    (k:=k) (m:=min q (d-1)) (l:=min l a) (by omega) (by omega) (by omega)
  rwa [show min q (d-1)+(q-(d-1)) = q by omega,show min l a+(l-a) = l by omega] at hz

end
end Harborth.EvenScalar.Grid.Odd
