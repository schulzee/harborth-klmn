import ThreeOdd47TransferTests
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Finset
structure Index where
  i : ℕ
  x : ℕ
  y : ℕ
  s : ℕ
  t : ℕ

namespace Index
def n (p : Index) := p.y+p.t
def D (a : ℕ) (p : Index) := 2*a+p.i-(p.x+p.s+2)
def ok (a b : ℕ) (p : Index) := box a b p.i p.x p.y p.s p.t
def weight (a : ℕ) (p : Index) := if p.i ≤ p.n then p.D a else min (p.D a) p.i
def stage (N : ℕ) (p : Index) := if p.i ≤ p.n+1 then N else p.n
def rank (a : ℕ) (p : Index) := if p.i ≤ p.n+1 then p.weight a else 0

theorem maximize {U : Type} {V : U → Prop} (r : U → ℕ) (h : ∃ p, V p)
    (N : ℕ) (b : ∀ p, V p → r p ≤ N) :
    ∃ p, V p ∧ ∀ q, V q → r q ≤ r p := by
  classical
  let T := (range (N+1)).filter (fun k => ∃ p, V p ∧ r p = k)
  have mem (p) (hp : V p) : r p ∈ T :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (b p hp)),p,hp,rfl⟩
  obtain ⟨u,hu⟩ := h
  have ne : T.Nonempty := ⟨_,mem u hu⟩
  obtain ⟨p,hp,e⟩ := (mem_filter.mp (max'_mem T ne)).2
  exact ⟨p,hp,fun q hq => by rw [e]; exact le_max' T _ (mem q hq)⟩

def Prior (a N : ℕ) (p q : Index) : Prop :=
  q.stage N > p.stage N ∨
    (q.stage N = p.stage N ∧ (q.rank a > p.rank a ∨
      (q.rank a = p.rank a ∧ (q.i > p.i ∨ (q.i = p.i ∧ q.s < p.s)))))

theorem top {V : Index → Prop} (h : ∃ p, V p)
    (a N : ℕ) (b : ∀ p, V p → p.i < N ∧ p.s < a) :
    ∃ p, V p ∧ ∀ q, Prior a N p q → ¬ V q := by
  obtain ⟨u,hu,mu⟩ := maximize (stage N) h N (by
    intro p hp; have := b p hp; unfold stage; split <;> omega)
  let U := fun p => V p ∧ stage N p = stage N u
  obtain ⟨v,hv,mv⟩ := maximize (rank a) (V:=U) ⟨u,hu,rfl⟩ (2*a+N) (by
    intro p hp; have := b p hp.1; unfold rank weight D; split_ifs <;> omega)
  let W := fun p => U p ∧ rank a p = rank a v
  obtain ⟨w,hw,mw⟩ := maximize i (V:=W) ⟨v,hv,rfl⟩ N (by
    intro p hp; exact (b p hp.1.1).1.le)
  let Z := fun p => W p ∧ p.i = w.i
  obtain ⟨z,hz,mz⟩ := maximize (fun p => a-p.s) (V:=Z) ⟨w,hw,rfl⟩ a
    (fun p _ => Nat.sub_le _ _)
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := hz
  refine ⟨z,h₀,?_⟩
  intro q prior hq
  rcases prior with lt|⟨e,lt|⟨f,lt|⟨g,lt⟩⟩⟩
  · have := mu q hq; omega
  · have := mv q ⟨hq,e.trans h₁⟩; omega
  · have := mw q ⟨⟨hq,e.trans h₁⟩,f.trans h₂⟩; omega
  · have := mz q ⟨⟨⟨hq,e.trans h₁⟩,f.trans h₂⟩,g.trans h₃⟩
    have := (b z h₀).2
    omega

theorem prior_shift {p q : Index} {a N : ℕ} (h : p.i < N)
    (hi : q.i = p.i+1) (hn : q.n = p.n+1) (hd : q.D a = p.D a) :
    Prior a N p q := by
  unfold Prior stage rank weight
  split_ifs <;> omega

theorem prior_diag {p q : Index} {a N : ℕ}
    (hi : p.i ≤ p.n) (hk : p.i ≤ q.i) (hn : q.n+p.i = p.n+q.i)
    (hd : q.D a = p.D a) (hs : p.i = q.i → q.s < p.s) : Prior a N p q := by
  unfold Prior stage rank weight
  split_ifs <;> omega

theorem prior_row {p q : Index} {a N : ℕ}
    (hi : q.i = p.i) (hn : q.n = p.n) (hd : q.D a = p.D a)
    (hs : q.s < p.s) : Prior a N p q := by
  unfold Prior stage rank weight
  rw [hi,hn,hd]
  simp [hs]

#print axioms top
end Index
end
end Harborth.ThreeOdd47.Slot.Transfer
