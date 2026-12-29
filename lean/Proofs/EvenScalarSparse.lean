import EvenScalarMask
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] [CharP K 2]
variable {a d : ℕ} (G : Grid K (2*a) (2*d))
variable {φ F : Mask K (2*a) (2*d)}

def bracket (φ : Mask K (2*a) (2*d)) (P : Tri K) (k m l : ℕ) :=
  G.H φ (fun x v y => (x+y) * P x v y * (x^k * v^m * y^l))

def cell (F : Mask K (2*a) (2*d)) (P : Tri K) : Mask K (2*a) (2*d) :=
  fun p q j => G.wt p q j * F p q j * ((G.s p + G.s q) * P (G.s p) (G.u j) (G.s q))

omit [CharP K 2] in
theorem bracket_eq (P : Tri K) (k m l : ℕ) :
    G.bracket F P k m l =
    ∑ q, (∑ p, (∑ j, G.cell F P p q j * G.u j ^ m) * G.s p ^ k) * G.s q ^ l := by
  simp only [bracket,H,Finset.sum_mul,cell]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

def Changed (F : Mask K (2*a) (2*d)) (p q : Fin (2*a)) (j : Fin (2*d)) :=
  p ≠ q ∧ F p q j ≠ 0

def Full (F : Mask K (2*a) (2*d)) :=
  Rank G.s G.u (a-3) (d+1) (a+1) (Changed F)

theorem forced (ha : 3 ≤ a) (hd : 3 ≤ d) (split : Split φ F) (full : G.Full F)
    {P : Tri K} (deg : Box (a-1) (d-2) (a-3) P)
    (zero : ∀ k < a-3, ∀ m ≤ d, ∀ l ≤ a, G.bracket φ P k m l = 0) :
    ∀ p q j, Changed F p q j → P (G.s p) (G.u j) (G.s q) = 0 := by
  have van : ∀ p q j, G.cell F P p q j = 0 := by
    apply full
    · intro p q j ne
      by_cases e : p = q
      · simp [cell,e,CharTwo.add_self_eq_zero]
      have z : F p q j = 0 := by by_contra t; exact ne ⟨e,t⟩
      simp [cell,z]
    intro k hk m hm l hl
    rw [← bracket_eq]
    have t := zero k hk m (by omega) l (by omega)
    unfold bracket at t ⊢
    rw [G.visible split _ _] at t
    · exact t
    · exact ((Box.w.mul deg (le_refl _) (le_refl _) (le_refl _)).mul
        (Box.powers k m l) (by omega) (by omega) (by omega))
    · intro x v
      simp [CharTwo.add_self_eq_zero]
  intro p q j h
  have ne : G.s p + G.s q ≠ 0 := by
    rw [← CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr (G.hs.ne h.1)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (van p q j)).resolve_left
    (mul_ne_zero (G.wt_ne p q j) h.2))).resolve_left ne

def scalar (φ : Mask K (2*a) (2*d)) (τ : K) (D U A B : Tri K) :=
  G.H φ (fun x v y => y * (U x v y * A x v y + (D x v y + τ * U x v y) * B x v y))

theorem scalar_zero (ha : 3 ≤ a) (hd : 3 ≤ d) (split : Split φ F) (full : G.Full F)
    (τ : K) {D U A B : Tri K}
    (dd : Box (a-1) (d-2) (a-3) D) (du : Box (a-3) (d-3) (a-4) U)
    (u3 : a = 3 → U = 0)
    (da : Box (a+1) (d-1) (a+1) A) (db : Box (a-1) (d-2) (a-1) B)
    (ad : ∀ x v, A x v x = 0) (bd : ∀ x v, B x v x = 0)
    (zd : ∀ k < a-3, ∀ m ≤ d, ∀ l ≤ a, G.bracket φ D k m l = 0)
    (zu : ∀ k < a-3, ∀ m ≤ d+1, ∀ l ≤ a+1, G.bracket φ U k m l = 0) :
    G.scalar φ τ D U A B = 0 := by
  have u := (Box.konst (1:K)).mul du (g:=a-1) (h:=d-2) (i:=a-3) (by omega) (by omega) (by omega)
  simp only [one_mul] at u
  have vz := G.forced ha hd split full dd zd
  have uz := G.forced ha hd split full u (fun k hk m hm l hl => zu k hk m (by omega) l (by omega))
  have dU : Box (2*a-2) (2*d-2) (2*a-3) (fun x v y => U x v y * A x v y) := by
    by_cases small : a = 3
    · simp only [u3 small,Pi.zero_apply,zero_mul]
      exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
    exact du.mul da (by omega) (by omega) (by omega)
  have dt := dd.add ((Box.konst τ).mul du (by omega) (by omega) (by omega))
  have prod := dU.add (dt.mul db (by omega) (by omega) (by omega))
  unfold scalar
  rw [G.visible split (Box.Y.mul prod (by omega) (by omega) (by omega))
    (fun x v => by simp [ad,bd])]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ =>
    Finset.sum_eq_zero fun j _ => ?_
  by_cases pq : p = q
  · simp [pq,ad,bd]
  by_cases h : F p q j = 0
  · simp [h]
  simp [vz p q j ⟨pq,h⟩,uz p q j ⟨pq,h⟩]

#print axioms forced
#print axioms scalar_zero
end
end Harborth.EvenScalar.Grid
