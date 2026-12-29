import SpokeBasisPoly

/-! Unit triangular change of the radial index. The coefficient of an
increase by n is a binomial coefficient. -/
namespace Harborth.BasePaper.Spoke.Four
open Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

def gap (p : Index a 2 h) := h + min p.j a - (p.j-2) - p.k

def raise (p : Index a 2 h) (n : ℕ) : Index a 2 h :=
  ⟨p.j,p.k + min n (gap p),p.hj,by have := p.hk; unfold gap; omega⟩

def transition (p q : Index a 2 h) : K :=
  ∑ n ∈ range (gap p+1), if raise p n = q then ((gap p).choose n:K) else 0

theorem transition_diag (p : Index a 2 h) : transition p p = (1:K) := by
  unfold transition
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · have e : raise p 0 = p := by ext <;> simp [raise]
    simp [e]
  intro n hn hne
  apply if_neg
  intro eq
  have he := congrArg Index.k eq
  change p.k + min n (gap p) = p.k at he
  have := mem_range.mp hn
  omega

theorem transition_lt {p q : Index a 2 h} (ne : p ≠ q)
    (h : transition p q ≠ (0:K)) : p.k < q.k := by
  obtain ⟨n,hn,he⟩ := exists_ne_zero_of_sum_ne_zero h
  have e : raise p n = q := by
    by_contra x
    exact he (if_neg x)
  have nk : p.k ≠ q.k := by
    intro ek
    have ej := congrArg Index.j e
    exact ne (Index.ext ej ek)
  have kg := congrArg Index.k e
  change p.k + min n (gap p) = q.k at kg
  omega

theorem transition_le {p q : Index a 2 h} (h : transition p q ≠ (0:K)) : p.k ≤ q.k := by
  by_cases e : p = q
  · exact e ▸ le_rfl
  exact (transition_lt e h).le

def transform (U : Index a 2 h → Index a 2 h → K) (p q : Index a 2 h) :=
  ∑ i, ∑ j, U i j * transition i p * transition j q

theorem transform_sym (U : Index a 2 h → Index a 2 h → K)
    (sym : ∀ p q, U p q = U q p) (p q : Index a 2 h) :
    transform U p q = transform U q p := by
  unfold transform
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [sym i j,mul_right_comm]

theorem transform_ne (U : Index a 2 h → Index a 2 h → K)
    (ne : U ≠ 0) : transform U ≠ 0 := by
  intro z
  apply ne
  funext p q
  suffices ∀ m : ℕ, ∀ i j : Index a 2 h, i.k+j.k ≤ m → U i j = 0 from this _ _ _ le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j le
    have aux (a b : Index _ 2 _) (dif : a ≠ i ∨ b ≠ j) :
        U a b * transition a i * transition b j = 0 := by
      by_cases e : transition a i = (0:K)
      · simp [e]
      by_cases f : transition b j = (0:K)
      · simp [f]
      have l := transition_le e
      have r := transition_le f
      have lt : a.k + b.k < m := by
        rcases dif with u|u
        · have := transition_lt u e; omega
        · have := transition_lt u f; omega
      rw [ih _ lt a b le_rfl,zero_mul,zero_mul]
    have ze : transform U i j = 0 := congrFun (congrFun z i) j
    unfold transform at ze
    rw [sum_eq_single_of_mem i (mem_univ _) (fun a _ ha => sum_eq_zero fun b _ => aux a b (.inl ha)),
      sum_eq_single_of_mem j (mem_univ _) (fun b _ hb => aux i b (.inr hb)),
      transition_diag,transition_diag,mul_one,mul_one] at ze
    exact ze

#print axioms transform_ne
end
end Harborth.BasePaper.Spoke.Four

namespace Harborth.BasePaper.Spoke.Four
open Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}
local notation "Ix" => Index a 2 h

theorem transform_eval (U : Ix → Ix → K) (x y : Ix → K) :
    ∑ p, ∑ q, transform U p q * x p * y q =
      ∑ i, ∑ j, U i j * (∑ p, transition i p * x p) * (∑ q, transition j q * y q) := by
  let z (s t : Ix × Ix) :=
    U t.1 t.2 * transition t.1 s.1 * transition t.2 s.2 * x s.1 * y s.2
  calc
    _ = ∑ s, ∑ t, z s t := by simp only [Fintype.sum_prod_type,z,transform,sum_mul]
    _ = ∑ t, ∑ s, z s t := sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type,z,mul_sum,sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem transition_eval (p : Ix) (x : Ix → K) :
    ∑ q, transition p q * x q =
      ∑ n ∈ range (gap p+1), ((gap p).choose n:K) * x (raise p n) := by
  simp only [transition,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp [ite_mul]

#print axioms transform_eval
end
end Harborth.BasePaper.Spoke.Four
