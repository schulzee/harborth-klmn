import ArcSeparate

/-! Read a mesh as a polygonal drawing. Segment zero is the leading
    ray at the source. Every later segment lies in the tail. -/
namespace Harborth.Arc
open Harborth.Two Harborth.Two.GridModel Harborth.Upper Harborth.Ribbon.Straight
noncomputable section
variable {m n N : ℕ} {D : Drawing m n}

theorem convert (M : Mesh D N) :
    ∃ P : Polygonal m n, ∀ e, ∀ s ∈ P.pieces e, ∃ i, s = part M.q e i := by
  let pos : Place 2 m n := fun v => M.q (.inl v)
  let bend (e : E m n) := M.q (idx e 0)
  let tail (e : E m n) := chain (fun i : Fin (N+1) => M.q (idx e i))
  have nt {e : E m n} (he : realEdge e) : Function.Injective (idx (N:=N) e) := by
    intro i j h
    exact Fin.succ_injective _ (node_inj (N:=N) he (a₁:=i.succ) (a₂:=j.succ) h)
  have span {e : E m n} (he : realEdge e) : head (N:=N) e ≠ idx e 0 :=
    (node_inj (N:=N) he).ne (show (0 : Fin (N+2)) ≠ (0 : Fin (N+1)).succ from (Fin.succ_ne_zero _).symm)
  have nb {e d : E m n} (h : siblings e d) : idx (N:=N) e 0 ≠ idx d 0 :=
    sibling_ne h (0 : Fin (N+1)).succ (0 : Fin (N+1)).succ (Fin.succ_ne_zero _)
  have memTail (e : E m n) (s) (hs : s ∈ tail e) :
      ∃ i, i ≠ 0 ∧ s = part M.q e i := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
    exact ⟨i.succ, Fin.succ_ne_zero _, hi.symm⟩
  have memAll (e : E m n) (s) (hs : s ∈ seg (pos (src e)) (bend e) :: tail e) :
      ∃ i, s = part M.q e i := by
    rcases List.mem_cons.mp hs with h|h
    · exact ⟨0,h⟩
    · obtain ⟨i,_,hi⟩ := memTail e s h
      exact ⟨i,hi⟩
  refine ⟨⟨pos,?_,bend,tail,?_,?_,?_,?_,?_,?_⟩,memAll⟩
  · intro v w h
    exact Sum.inl.inj (M.hx (congrArg Prod.fst h))
  · intro e he
    exact M.hx.ne (span he)
  · intro e he
    have hw := chain_walk (fun i : Fin (N+1) => M.q (idx e i)) (fun i =>
      M.hx.ne ((nt he).ne (show i.castSucc ≠ i.succ by intro h; simpa using congrArg Fin.val h)))
    have ends : idx (N:=N) e (Fin.last N) = .inl (dst e) := by simp [idx]
    rw [ends] at hw
    exact hw
  · intro e d h s hs t ht
    obtain ⟨i,rfl⟩ := memAll e s hs
    obtain ⟨j,rfl⟩ := memAll d t ht
    exact sep_free M h i j
  · intro i j k h
    exact M.hx.ne (nb ⟨i,j,k,h,rfl,rfl⟩)
  · intro i j k h
    exact M.det _ _ _ (span (ordinary_live i j)) (span (ordinary_live i k))
      (nb ⟨i,j,k,h,rfl,rfl⟩)
  · intro i j k h s hs t ht
    have sib : siblings (ordinary i,j) (ordinary i,k) := ⟨i,j,k,h,rfl,rfl⟩
    obtain ⟨a,ha,rfl⟩ := memTail (ordinary i,j) s hs
    obtain ⟨b,rfl⟩ := memAll (ordinary i,k) t ht
    exact clear (sep_sibling M sib a b ha) (M.star _ _ sib a b ha)

#print axioms convert
end
end Harborth.Arc
