import TripPeelCount
namespace Harborth.TripArc.Peel
open Harborth.Upper Harborth.MainConjecture Cut Finset
open scoped Classical
noncomputable section
variable {l m n : ℕ}
abbrev A (v : Fin n) (i : Fin l) : Edge l m n := .inr (.inr (v,i))
abbrev B (v : Fin n) (j : Fin m) : Edge l m n := .inr (.inl (j,v))
abbrev core (i : Fin l) (j : Fin m) : Edge l m n := .inl (i,j)
variable (D : Drawing l m n) (u v : Fin n)

theorem sections :
    cross D (star u) (star v) =
    (cross D (A u) (A v) + cross D (A u) (B v)) +
    (cross D (B u) (A v) + cross D (B u) (B v)) := by
  unfold cross
  rw [split_star u (fun e => ∑ i, score D e (star v i))]
  simp_rw [split_star v (score D _),sum_add_distrib]

theorem coreA (ne : u ≠ v) (h : cross D (star u) (star v) = 0) (j : Fin m) :
    z l ≤ cross D (A u) (fun i => core i j) + cross D (A v) (fun i => core i j) := by
  let f := finSumFinEquiv (m:=m) (n:=n)
  have e (w : Fin n) : (fun i => (cutA (l:=l) (m:=m) (n:=n)).flip.edge (f (.inr w),i)) =
      (A (m:=m) w) := by
    funext i; simp [Cut.flip,cutA,merge,f,ca,A]
  have b : (fun i => (cutA (l:=l) (m:=m) (n:=n)).flip.edge (f (.inl j),i)) =
      (fun i => core (n:=n) i j) := by
    funext i; simp [Cut.flip,cutA,merge,f,ab,core]
  have t := third D cutA.flip (f (.inr u)) (f (.inr v)) (f (.inl j))
    (f.injective.ne (by simp [ne])) (f.injective.ne (by simp)) (f.injective.ne (by simp))
  rw [e,e,b] at t
  rw [sections] at h
  exact t (by omega)

theorem coreB (ne : u ≠ v) (h : cross D (star u) (star v) = 0) (i : Fin l) :
    z m ≤ cross D (B u) (fun j => core i j) + cross D (B v) (fun j => core i j) := by
  let f := finSumFinEquiv (m:=n) (n:=l)
  have e (w : Fin n) : (fun j => (cutB (l:=l) (m:=m) (n:=n)).flip.edge (f (.inl w),j)) =
      (B (l:=l) w) := by
    funext j; simp [Cut.flip,cutB,merge,f,bc,B]
  have b : (fun j => (cutB (l:=l) (m:=m) (n:=n)).flip.edge (f (.inr i),j)) =
      (fun j => core (n:=n) i j) := by
    funext j; simp [Cut.flip,cutB,merge,f,ab,core]
  have t := third D cutB.flip (f (.inl u)) (f (.inl v)) (f (.inr i))
    (f.injective.ne (by simp [ne])) (f.injective.ne (by simp)) (f.injective.ne (by simp))
  rw [e,e,b] at t
  rw [sections] at h
  exact t (by omega)

def against (u : Fin n) : ℕ :=
  ∑ i : Fin l, ∑ j : Fin m, ∑ a, score D (core i j) (star u a)

theorem against_split :
    against D u = (∑ j : Fin m, cross D (A u) (fun i => core i j)) +
      ∑ i : Fin l, cross D (B u) (fun j => core i j) := by
  unfold against
  simp_rw [split_star u (score D _),sum_add_distrib]
  rw [sum_comm (f:=fun i j => ∑ a, score D (core i j) (A u a))]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    exact cross_symm D (fun i => core i j) (A u)
  · refine sum_congr rfl fun i _ => ?_
    exact cross_symm D (fun j => core i j) (B u)

theorem two_core (ne : u ≠ v) (h : cross D (star u) (star v) = 0) :
    m*z l+l*z m ≤ against D u + against D v := by
  have a := sum_le_sum (s:=univ) (fun j _ => coreA D u v ne h j)
  have b := sum_le_sum (s:=univ) (fun i _ => coreB D u v ne h i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a b
  rw [against_split,against_split]
  omega

theorem loss_eq (P : Drawing l m (n+2)) (c : Fin n ↪ Fin (n+2)) (w : Fin (n+2)) :
    loss P c w = against P w + ∑ i, cross P (star w) (star (c i)) := by
  unfold loss
  rw [by_star (fun e => ∑ i, score P (rest l m c e) (star w i))]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
  rw [cross_symm]
  have a (g : Edge l m (n+2) → ℕ) :
      (∑ j, g (rest l m c (star i j))) = ∑ j, g (star (c i) j) := by
    rw [split_star i (fun e => g (rest l m c e)),split_star (c i) g]
    rfl
  exact a (fun e => ∑ j, score P e (star w j))

#print axioms two_core
end
end Harborth.TripArc.Peel
