import SixColumnOrthogonal
/-! Odd interior-square detector. The proof uses the two mixed derivations
of the squared tournament identity, and permits arbitrary tournaments. -/
namespace Harborth.SixColumn
open Harborth.EvenScalar Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n d : ℕ} {u : Fin n → K} {B T : Sq n K}

def Alt (B : Sq n K) := (∀ i j, B i j = B j i) ∧ ∀ i, B i i = 0

lemma divide_box (hu : Function.Injective u) (hn : 2*d+1 ≤ n)
    (h : Box u B (d+1)) (s : Alt B) :
    ∃ G, Divides u B G ∧ Box u G d ∧ ∀ i j, G i j = G j i := by
  by_cases hn1 : n = 1
  · refine ⟨0,?_,?_,fun _ _ => rfl⟩
    · intro i j
      have e : i=j := by omega
      subst j; simp [s.2]
    · constructor <;> intro i p _ <;> simp [M]
  have low : Low u (wt u) B (n-2) := by
    intro p q hp
    by_cases hq : q+d+1 < n
    · simp only [MM,fun i => h.1 i q (by omega)]; simp [M]
    rw [← MM_flip]
    have e (i) : M u (wt u) ((Function.swap B) i) p = 0 := h.2 i p (by omega)
    simp only [MM,e]; simp [M]
  let G := quotient u (wt u) B
  have div : Divides u B G := quotient_divides hu _ s.2
  have sym : ∀ i j, G i j = G j i := by
    have f := quotient_flip low hu (lagrangeWeight_ne_zero hu) (by omega) s.2
    rw [show Function.swap B = B by funext i j; exact s.1 j i] at f
    exact fun i j => congrFun (congrFun f i) j
  have bound (i) : Bound u (G i) d := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (quotient_low low hu (lagrangeWeight_ne_zero hu) s.2).right hu
        (lagrangeWeight_ne_zero hu) (by omega) i
    | succ k ih =>
      intro hk
      have e : M u (wt u) (B i) k = u i * M u (wt u) (G i) k + M u (wt u) (G i) (k+1) := by
        simp only [M,div i,pow_succ,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h.1 i k (by omega),ih (by omega),mul_zero,zero_add] at e
      exact e.symm
  exact ⟨G,div,⟨bound,fun i => by rw [show (fun j => G j i) = G i by funext j; exact sym j i]; exact bound i⟩,sym⟩

def Independent (u : Fin n → K) :=
  ∀ v : Fin n → K, ∃ D : Derivation ℤ K K, ∀ i, D (u i) = v i

def Tour (T : Sq n K) :=
  (∀ i j, T i j ^ 2 = T i j) ∧ ∀ i j, i ≠ j → T i j + T j i = 1

def value (u : Fin n → K) (B : Sq n K) :=
  ∑ i, wt u i * ∑ j, wt u j * B i j

lemma diagonal_square_le (hu : Function.Injective u) (ind : Independent u)
    (ht : Tour T) (hn : 2*d ≤ n) (h : Box u B d) (s : ∀ i j, B i j = B j i)
    (z : value u (fun i j => T i j * (u i + u j) * B i j ^ 2) = 0) :
    ∀ i, B i i = 0 := by
  have flip (V : Sq n K) : value u (Function.swap V) = value u V := by
    simp only [value,Function.swap,Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have add (V W : Sq n K) : value u (fun i j => V i j + W i j) =
      value u V + value u W := by simp [value,mul_add,Finset.sum_add_distrib]
  let V := fun i j => T i j * u i * B i j ^ 2
  let W := fun i j => T i j * u j * B i j ^ 2
  have zz : value u (fun i j => V i j + Function.swap W i j) = 0 := by
    rw [add,flip W,← add,← z]
    congr 1
    funext i j
    simp only [V,W]; ring
  have off (i j) : V i j + Function.swap W i j =
      u i * B i j ^ 2 + (if j = i then u i * B i i ^ 2 else 0) := by
    by_cases e : j=i
    · subst j; simp [V,W,Function.swap,CharTwo.add_self_eq_zero]
    simp only [V,W,Function.swap,if_neg e,s j i,add_zero,← add_mul,ht.2 i j (Ne.symm e),one_mul]
  have allzero (i) : (∑ j, wt u j * (u i * B i j ^ 2)) = 0 := by
    convert congrArg (fun x => u i * x) (dual hu _ _ d (h.1 i)
      (fun p hp => h.1 i p (by omega))) using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
  simp only [value,off,mul_add,Finset.sum_add_distrib,allzero,zero_add,mul_ite,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at zz
  have diag : ∑ i, u i * (wt u i * B i i) ^ 2 = 0 := by
    rw [← zz]
    exact Finset.sum_congr rfl fun _ _ => by ring
  intro i
  obtain ⟨D,hD⟩ := ind (fun j => if j=i then 1 else 0)
  have e := congrArg D diag
  simp only [map_sum,map_zero,D.leibniz,d_sq,hD,zero_add,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp e)).resolve_left (lagrangeWeight_ne_zero hu i)

lemma diagonal_square (hu : Function.Injective u) (ind : Independent u)
    (ht : Tour T) (hn : 2*d < n) (h : Box u B d) (s : ∀ i j, B i j = B j i)
    (z : value u (fun i j => T i j * (u i + u j) * B i j ^ 2) = 0) :
    ∀ i, B i i = 0 :=
  diagonal_square_le hu ind ht hn.le h s z
end
end Harborth.SixColumn
