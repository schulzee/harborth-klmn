import BipSeparate
import KTwoDrawing

/-! Polygonal model of the bipartite subdivision. Every row is a star;
    its rotation comes from the initial segment directions. -/
namespace Harborth.Bip
open Harborth.Two Harborth.Ribbon Harborth.Ribbon.Straight
noncomputable section
variable {m n N : ℕ} {D : Drawing (m+2) (n+2)}

theorem convert (M : Mesh D N) :
    ∃ (x : Row m → Point) (y : Row n → Point)
      (p : Cell m n → List Segment) (σ : Row m → Equiv.Perm (Row n)),
      (∀ e, Walk (x e.1) (y e.2) (p e)) ∧
      (∀ e d, Indep e d → ∀ s ∈ p e, ∀ t ∈ p d, Segment.Separate s t) ∧
      (∀ i j k, j ≠ k → Pair (p (i,j)) (p (i,k)) (decide ((σ i).symm j < (σ i).symm k))) ∧
      ∀ e, ∀ s ∈ p e, ∃ i, s = part M.q e i := by
  let x (i : Row m) := M.q (.inl (.inl i))
  let y (j : Row n) := M.q (.inl (.inr j))
  let bend (e : Cell m n) := M.q (idx e 0)
  let tail (e : Cell m n) := Arc.chain (fun i : Fin (N+1) => M.q (idx e i))
  let p (e : Cell m n) := seg (x e.1) (bend e) :: tail e
  have nt (e : Cell m n) : Function.Injective (idx (N:=N) e) := by
    intro i j h
    exact Fin.succ_injective _ (node_inj (N:=N) e (a₁:=i.succ) (a₂:=j.succ) h)
  have span (e : Cell m n) : head (N:=N) e ≠ idx e 0 :=
    (node_inj (N:=N) e).ne (show (0 : Fin (N+2)) ≠ (0 : Fin (N+1)).succ from (Fin.succ_ne_zero _).symm)
  have nb (i : Row m) {j k : Row n} (h : j ≠ k) : idx (N:=N) (i,j) 0 ≠ idx (i,k) 0 :=
    sibling_ne (e:=(i,j)) (d:=(i,k)) ⟨rfl,h⟩ (0 : Fin (N+1)).succ (0 : Fin (N+1)).succ (Fin.succ_ne_zero _)
  have memTail (e : Cell m n) (s) (hs : s ∈ tail e) :
      ∃ i, i ≠ 0 ∧ s = part M.q e i := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
    exact ⟨i.succ, Fin.succ_ne_zero _, hi.symm⟩
  have memAll (e : Cell m n) (s) (hs : s ∈ p e) : ∃ i, s = part M.q e i := by
    rcases List.mem_cons.mp hs with h|h
    · exact ⟨0,h⟩
    · obtain ⟨i,_,hi⟩ := memTail e s h
      exact ⟨i,hi⟩
  have clear (i : Row m) (j k : Row n) (h : j ≠ k) : Apart (tail (i,j)) (p (i,k)) := by
    intro s hs t ht
    obtain ⟨a,ha,rfl⟩ := memTail (i,j) s hs
    obtain ⟨b,rfl⟩ := memAll (i,k) t ht
    exact Arc.clear (sep_sibling M (e:=(i,j)) (d:=(i,k)) ⟨rfl,h⟩ a b ha)
      (M.star (i,j) (i,k) ⟨rfl,h⟩ a b ha)
  have order (i : Row m) : ∃ σ : Equiv.Perm (Row n), ∀ j k, j ≠ k →
      Pair (p (i,j)) (p (i,k)) (decide (σ.symm j < σ.symm k)) := by
    have ne (j) : (x i).1 ≠ (bend (i,j)).1 := M.hx.ne (span (i,j))
    have rays (j k : Row n) (h : j ≠ k) : Upper.det (x i) (bend (i,j)) (bend (i,k)) ≠ 0 :=
      M.det _ _ _ (span (i,j)) (span (i,k)) (nb i h)
    have inj : Function.Injective (fun j => key (x i) (bend (i,j))) := by
      intro j k e
      by_contra h
      exact key_ne (ne j) (ne k) (M.hx.ne (nb i h)) (rays j k h) e
    obtain ⟨σ,hs⟩ := GridModel.sortKey _ inj
    refine ⟨σ,fun j k h => ?_⟩
    rw [show decide (σ.symm j < σ.symm k) =
        decide (key (x i) (bend (i,j)) < key (x i) (bend (i,k))) from
      decide_eq_decide.mpr (hs j k)]
    refine Pair.meet (as := []) (cs := []) (bs := tail (i,j)) (ds := tail (i,k))
      (.inl (joint (ne j) (ne k) (M.hx.ne (nb i h)) (rays j k h))) (clear i j k h) ?_
    intro s hs t ht
    rw [List.mem_singleton] at hs
    subst s
    exact (clear i k j h.symm t ht _ (List.mem_cons_self ..)).symm
  choose σ hσ using order
  refine ⟨x,y,p,σ,?_,?_,hσ,memAll⟩
  · intro e
    have hw := Arc.chain_walk (fun i : Fin (N+1) => M.q (idx e i)) (fun i =>
      M.hx.ne ((nt e).ne (show i.castSucc ≠ i.succ by intro h; simpa using congrArg Fin.val h)))
    have ends : idx (N:=N) e (Fin.last N) = .inl (.inr e.2) := by simp [idx]
    rw [ends] at hw
    exact Walk.cons (endpoints (M.hx.ne (span e))) hw
  · intro e d h s hs t ht
    obtain ⟨i,rfl⟩ := memAll e s hs
    obtain ⟨j,rfl⟩ := memAll d t ht
    exact sep_free M h i j

#print axioms convert
end
end Harborth.Bip
