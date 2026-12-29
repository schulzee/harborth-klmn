import SpokeBasisPoly
/-! §5. Orders as minima over the nonzero polynomial coefficients. -/
namespace Harborth.BasePaper.Spoke
open Polynomial
noncomputable section
variable {a d h m n : ℕ} {K : Type} [Field K]
abbrev PolyMat (K : Type) [Field K] (a d h : ℕ) := Index a d h → Index a d h → K[X]
structure Orders (F : PolyMat K a d h) (m n : ℕ) : Prop where
  spoke : ∀ p q t, (F p q).coeff t ≠ 0 → m ≤ t + (p.k-h) + (q.k-h)
  grid : ∀ p q t, (F p q).coeff t ≠ 0 → n ≤ t + (h-p.k) + (h-q.k)
  spokeEq : ∃ p q t, (F p q).coeff t ≠ 0 ∧ m = t + (p.k-h) + (q.k-h)
  gridEq : ∃ p q t, (F p q).coeff t ≠ 0 ∧ n = t + (h-p.k) + (h-q.k)

def U (F : PolyMat K a d h) (n : ℕ) (p q : Index a d h) : K :=
  if (h-p.k) + (h-q.k) ≤ n then (F p q).coeff (n - ((h-p.k)+(h-q.k))) else 0

def M (F : PolyMat K a d h) (m : ℕ) (p q : Index a d h) : K :=
  if (p.k-h) + (q.k-h) ≤ m then (F p q).coeff (m - ((p.k-h)+(q.k-h))) else 0

variable {F : PolyMat K a d h}

theorem orders_exist (ne : ∃ i j, (F i j).coeff 0 ≠ 0) : ∃ m n, Orders F m n := by
  classical
  obtain ⟨i,j,hij⟩ := ne
  let f := fun m => ∃ p q t, (F p q).coeff t ≠ 0 ∧ m = t + (p.k-h) + (q.k-h)
  let g := fun n => ∃ p q t, (F p q).coeff t ≠ 0 ∧ n = t + (h-p.k) + (h-q.k)
  have hf : ∃ m, f m := ⟨_,i,j,0,hij,rfl⟩
  have hg : ∃ n, g n := ⟨_,i,j,0,hij,rfl⟩
  exact ⟨Nat.find hf,Nat.find hg,fun p q t ne => Nat.find_min' hf ⟨p,q,t,ne,rfl⟩,
    fun p q t ne => Nat.find_min' hg ⟨p,q,t,ne,rfl⟩,Nat.find_spec hf,Nat.find_spec hg⟩
namespace Orders
variable (ord : Orders F m n)
include ord

theorem support (strict : n < m) {p q} (ne : U F n p q ≠ 0) : 2*h + (m-n) ≤ p.k+q.k := by
  unfold U at ne
  split at ne
  · have := ord.spoke _ _ _ ne; omega
  contradiction

theorem spoke_cap (small : m ≤ n) {p q} (ne : M F m p q ≠ 0) : p.k+q.k ≤ 2*h := by
  unfold M at ne
  split at ne
  · have := ord.grid _ _ _ ne; omega
  contradiction

theorem pole_bound (strict : n < m) {p q} (ne : U F n p q ≠ 0) (hp : p.k < h) :
    h-p.k ≤ h ∧ (h-p.k)+(m-n) ≤ min a d := by
  have := ord.support strict ne
  have := q.hk
  omega

theorem mixed {p q t} (ne : (F p q).coeff t ≠ 0) :
    m + h ≤ t + (p.k-h) + (h-q.k) + q.k ∧
    n + p.k ≤ t + (p.k-h) + (h-q.k) + h := by
  have := ord.spoke _ _ _ ne
  have := ord.grid _ _ _ ne
  omega

theorem grid_ne : ∃ p q, U F n p q ≠ 0 := by
  obtain ⟨p,q,t,hx,he⟩ := ord.gridEq
  exact ⟨p,q,by rw [U,if_pos (by omega),show n - ((h-p.k)+(h-q.k)) = t by omega]; exact hx⟩

theorem spoke_ne : ∃ p q, M F m p q ≠ 0 := by
  obtain ⟨p,q,t,hx,he⟩ := ord.spokeEq
  exact ⟨p,q,by rw [M,if_pos (by omega),show m - ((p.k-h)+(q.k-h)) = t by omega]; exact hx⟩
end Orders
#print axioms orders_exist
#print axioms Orders.support
#print axioms Orders.pole_bound
end
end Harborth.BasePaper.Spoke
