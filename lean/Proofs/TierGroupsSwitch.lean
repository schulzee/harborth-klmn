import EvenStageNeighbour
/-! Card #207, Lemma 1. Every admissible change of the pairing is a
sum of edge-vertex switches. The construction works over any field
of characteristic two and specializes to bits over 𝔽₂. -/
namespace Harborth.EvenStage.Tier
open Finset
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}
def B1 (B : Pairing K m n) :=
  orthogonal B ∧ Adjacency B ∧ ∀ p i, B p i p i = 0

def rev (B : Pairing K m n) : Pairing K m n := fun p i q j => B q j p i

lemma bil_rev (B : Pairing K m n) (A C : EdgeVec K m n) : bil (rev B) A C = bil B C A := by
  simp only [bil,rev,mul_sum]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm_cycle]
  exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => sum_congr rfl fun i _ => by ring

lemma bil_add (B D : Pairing K m n) (A C : EdgeVec K m n) :
    bil (B+D) A C = bil B A C + bil D A C := by
  simp only [bil,Pi.add_apply,add_mul,mul_add,sum_add_distrib]

lemma bil_sub_left (B : Pairing K m n) (A C T : EdgeVec K m n) :
    bil B (A-C) T = bil B A T - bil B C T := by
  simp only [bil,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma bil_sub_right (B : Pairing K m n) (A C T : EdgeVec K m n) :
    bil B A (C-T) = bil B A C - bil B A T := by
  simp only [bil,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma bil_plus (B : Pairing K m n) (A C T : EdgeVec K m n) :
    bil B A (C+T) = bil B A C + bil B A T := by
  simp only [bil,Pi.add_apply,mul_add,sum_add_distrib]

def star (X : Fin m → Fin n → Fin m → K) (Y : Fin m → Fin n → Fin n → K) :
    Pairing K m n := fun p i q j => X p i q + Y p i j

lemma star_zero (X : Fin m → Fin n → Fin m → K) (Y : Fin m → Fin n → Fin n → K)
    (A C : EdgeVec K m n) (hc : cyclic C) : bil (star X Y) A C = 0 := by
  refine sum_eq_zero fun p _ => sum_eq_zero fun i _ => ?_
  simp only [star,add_mul,sum_add_distrib,← mul_sum,hc.1,mul_zero,zero_add]
  rw [sum_comm]
  simp only [← mul_sum,hc.2,mul_zero,sum_const_zero]

def toggle (B : Pairing K m n) (X : Fin m → Fin n → Fin m → K)
    (Y : Fin m → Fin n → Fin n → K) : Pairing K m n := B + (star X Y + rev (star X Y))

variable [CharP K 2] {B D : Pairing K m n}
lemma B1.toggle (h : B1 B) (X : Fin m → Fin n → Fin m → K)
    (Y : Fin m → Fin n → Fin n → K) : B1 (Tier.toggle B X Y) := by
  refine ⟨?_,?_,?_⟩
  · intro A C ha hc
    rw [Tier.toggle,bil_add,bil_add,bil_rev,star_zero _ _ _ _ hc,star_zero _ _ _ _ ha,
      h.1 _ _ ha hc,add_zero,add_zero]
  · intro p i q j
    rw [← h.2.1 p i q j]
    simp only [Tier.toggle,Pi.add_apply,rev]
    ring
  · intro p i
    simp [Tier.toggle,rev,h.2.2,CharTwo.add_self_eq_zero]

def triangular (B : Pairing K m n) : Pairing K m n := fun p i q j =>
  if toLex (p,i) < toLex (q,j) then B p i q j else 0

omit [CharP K 2] in
lemma triangular_add (sym : rev B = B) (diag : ∀ p i, B p i p i = 0) :
    triangular B + rev (triangular B) = B := by
  funext p i q j
  have e : B q j p i = B p i q j := congrFun (congrFun (congrFun (congrFun sym p) i) q) j
  simp only [Pi.add_apply,rev,triangular,e]
  rcases lt_trichotomy (toLex (p,i)) (toLex (q,j)) with u|u|u
  · simp [u,not_lt.mpr u.le]
  · have s : (p,i) = (q,j) := toLex.injective u
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj s
    simp [diag]
  simp [u,not_lt.mpr u.le]

theorem switches (b : B1 B) (d : B1 D) (r : Fin m) (t : Fin n) :
    ∃ X Y, D = toggle B X Y := by
  let H := B+D
  have sym : rev H = H := by
    funext p i q j
    have e := (b.2.1 p i q j).trans (d.2.1 p i q j).symm
    simp only [H,rev,Pi.add_apply]
    rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add] at e
    linear_combination -e + CharTwo.add_self_eq_zero (B q j p i) - CharTwo.add_self_eq_zero (D p i q j)
  have diag (p i) : H p i p i = 0 := by simp [H,b.2.2,d.2.2]
  have orth : orthogonal H := by
    intro A C ha hc
    rw [show H=B+D from rfl,bil_add,b.1 A C ha hc,d.1 A C ha hc,add_zero]
  let W (p i) (V : EdgeVec K m n) :=
    bil H (unit p i) V - bil (triangular H) (root r t p i) V
  refine ⟨fun p i q => W p i (unit q t - unit r t),fun p i j => W p i (unit r j),?_⟩
  have sw (A C) : bil H A C = bil H C A := by rw [← bil_rev H C A,sym]
  have combine (p i q j) :
      W p i (unit q t - unit r t) + W p i (unit r j) = W p i (root r t q j) := by
    simp only [W,root,bil_plus]; ring
  funext p i q j
  have h := orth _ _ ((path_root r t).2 p i) ((path_root r t).2 q j)
  have u : bil H (unit p i) (unit q j) = H p i q j := by
    rw [unit_bil]; simp [unit,ite_and,mul_ite,sum_ite_irrel]
  have g := congrArg (fun L => bil L (root r t p i) (root r t q j)) (triangular_add sym diag)
  simp only [bil_add,bil_rev] at g
  rw [bil_sub_left,bil_sub_right,bil_sub_right,u,sw (root r t p i) (unit q j)] at h
  simp only [toggle,Pi.add_apply,rev,star,combine,W]
  change B p i q j + D p i q j - _ - _ = 0 at h
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.sub_eq_add] at h
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add]
  linear_combination -h - g + CharTwo.add_self_eq_zero (D p i q j)

#print axioms switches
end
end Harborth.EvenStage.Tier
