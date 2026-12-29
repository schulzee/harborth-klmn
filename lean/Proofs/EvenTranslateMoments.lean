import EvenGapBridge
import EvenTranslateDefs
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

lemma lower_axis {T : Type} [Fintype T] {E : Type} [Field E] {n : ℕ} (δ : E)
    (x w : T → E) (h : ∀ k ≤ n, ∑ i, w i * (x i+δ)^k = 0) : ∑ i, w i * x i ^ n = 0 := by
  have eq (i : T) : x i ^ n = ∑ j ∈ Finset.range (n+1),
      (x i+δ)^j * (-δ)^(n-j) * (n.choose j : E) := by
    rw [← add_pow,add_neg_cancel_right]
  simp only [eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have z := h k (by simpa using Finset.mem_range.mp hk)
  rw [← zero_mul ((-δ)^(n-k) * (n.choose k : E)),← z, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma lower_all {T : Type} [Fintype T] {E : Type} [Field E] {p q r s : ℕ}
    (x y z w t : T → E) (δ ε : E)
    (h : ∀ a ≤ p, ∀ b ≤ q, ∀ c ≤ r, ∀ d ≤ s,
      ∑ i, t i * (x i+δ)^a * (y i+δ)^b * (z i+ε)^c * (w i+ε)^d = 0) :
    ∑ i, t i * x i^p * y i^q * z i^r * w i^s = 0 := by
  apply lower_axis ε w (fun i => t i * x i^p * y i^q * z i^r)
  intro d hd
  have l := lower_axis (n:=r) ε z (fun i => t i * x i^p * y i^q * (w i+ε)^d)
  refine Eq.trans (Finset.sum_congr rfl fun _ _ => ?_) (l ?_)
  · ring
  intro c hc
  have k := lower_axis (n:=q) δ y (fun i => t i * x i^p * (z i+ε)^c * (w i+ε)^d)
  refine Eq.trans (Finset.sum_congr rfl fun _ _ => ?_) (k ?_)
  · ring
  intro b hb
  have j := lower_axis (n:=p) δ x (fun i => t i * (y i+δ)^b * (z i+ε)^c * (w i+ε)^d)
  refine Eq.trans (Finset.sum_congr rfl fun _ _ => ?_) (j ?_)
  · ring
  intro a ha
  refine Eq.trans (Finset.sum_congr rfl fun _ _ => ?_) (h a ha b hb c hc d hd)
  ring

def Solves {a d : ℕ} (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d)) (F : Func K) :=
  Crossed D F ∧ InitialKeys a d (Ftest D b c F)

variable {a d : ℕ} (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))

lemma pull_keys {F : Func K}
    (φ : K →+* Fr K) (x y : Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + x) (hu : ∀ i, φ (D.u i) = base (D.u i) + y)
    (r t k l : ℕ) (hkey : ∀ r' ≤ r, ∀ t' ≤ t, ∀ k' ≤ k, ∀ l' ≤ l,
      keySum D b c F r' t' k' l' = 0) :
    ∑ i : Ix a d, base (ku D b c i) * base (D.u i.2.1)^r * base (D.u i.2.2.2)^t *
      base (D.x i.1)^k * base (D.x i.2.2.1)^l *
      φ (F (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1)) = 0 := by
  let z (i : Ix a d) := base (ku D b c i) * φ (F (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1))
  have h' := lower_all (T:=Ix a d) (p:=r) (q:=t) (r:=k) (s:=l)
    (fun i => base (D.u i.2.1)) (fun i => base (D.u i.2.2.2))
    (fun i => base (D.x i.1)) (fun i => base (D.x i.2.2.1)) z y x
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h' ?_)
  · unfold z; ring
  intro r' hr t' ht k' hk l' hl
  have e := congrArg φ (hkey _ hr _ ht _ hk _ hl)
  simp only [keySum,map_sum,map_mul,map_pow,map_zero,ku_shift D b c _ φ base x y hx hu,hx,hu] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  unfold z; ring

#print axioms pull_keys
end
end Harborth.EvenStage.OrderOne.Shift
