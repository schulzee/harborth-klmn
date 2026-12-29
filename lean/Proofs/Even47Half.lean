import Even47Support
namespace Harborth.Even47.Support
open Finset
variable {k : Type} [Field k] {a d u v s y : ℕ}

/-- Directness by coefficient extraction, for any finite family of pieces. -/
theorem extract (S : Finset Piece) (p : Piece → k)
    (h : ∀ i ∈ S, p i ≠ 0 → allowed a d u s v y i)
    (i : Piece) (hi : i ∈ S) (nz : p i ≠ 0) : ∑ j ∈ S, p j = p i := by
  apply sum_eq_single_of_mem i hi
  intro j hj hji
  by_contra w
  exact hji (unique_piece (h j hj w) (h i hi nz))

/-- At a fixed pair of column exponents, multiplication by s+Y.
The coordinates are the two row exponents, with coefficients extended by zero. -/
def raiseRow (f : ℕ → ℕ → k) (i j : ℕ) : k :=
  (if i = 0 then 0 else f (i-1) j) + (if j = 0 then 0 else f i (j-1))

theorem persist (f : ℕ → ℕ → k) (h : f s y ≠ 0) :
    ∃ i j, raiseRow f i j ≠ 0 ∧ s < i ∧ i+j = s+y+1 := by
  induction y generalizing s with
  | zero => exact ⟨s+1,0,by simpa [raiseRow] using h,by omega,by omega⟩
  | succ y ih =>
    by_cases z : raiseRow f (s+1) (y+1) = 0
    · have n : f (s+1) y ≠ 0 := by
        intro e
        exact h (by simpa [raiseRow,e] using z)
      obtain ⟨i,j,w,hi,e⟩ := ih n
      exact ⟨i,j,w,by omega,by omega⟩
    exact ⟨s+1,y+1,z,by omega,by omega⟩

theorem persist_degree (f : ℕ → ℕ → k) (h : f s y ≠ 0) (r : ℕ) :
    (∃ i j, (raiseRow^[r] f) i j ≠ 0 ∧ s+r ≤ i ∧ i+j = s+y+r) ∧
    (∃ i j, (raiseRow^[r] f) i j ≠ 0 ∧ y+r ≤ j ∧ i+j = s+y+r) := by
  induction r with
  | zero => exact ⟨⟨s,y,h,le_rfl,rfl⟩,⟨s,y,h,le_rfl,rfl⟩⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨⟨i,j,ne,lo,eq⟩,⟨m,n,nz,ly,ey⟩⟩ := ih
    obtain ⟨i',j',w,li,ei⟩ := persist _ ne
    obtain ⟨n',m',z,ln,en⟩ := persist (fun x y => (raiseRow^[r] f) y x) (s:=n) (y:=m) nz
    refine ⟨⟨i',j',w,by omega,by omega⟩,⟨m',n',?_,by omega,by omega⟩⟩
    simpa only [raiseRow,add_comm] using z

theorem persist_both (f : ℕ → ℕ → k) (h : f s y ≠ 0) (r : ℕ) :
    (∃ i j, (raiseRow^[r] f) i j ≠ 0 ∧ s ≤ i ∧ i+j = s+y+r) ∧
    (∃ i j, (raiseRow^[r] f) i j ≠ 0 ∧ y ≤ j ∧ i+j = s+y+r) := by
  obtain ⟨⟨i,j,w,hi,e⟩,⟨m,n,z,hn,d⟩⟩ := persist_degree f h r
  exact ⟨⟨i,j,w,by omega,e⟩,⟨m,n,z,by omega,d⟩⟩

/-- Lemma 9.14, choice of orientation after any number of exact divisions. -/
theorem choose_half (f : ℕ → ℕ → k) (r : ℕ)
    (H : ∀ i j, (raiseRow^[r] f) i j ≠ 0 → ∃ p, allowed a d u i v j p)
    (h : f s y ≠ 0) :
    (u+2 ≤ d ∧ s+1 ≤ a) ∨ (v+2 ≤ d ∧ y+1 ≤ a) := by
  obtain ⟨⟨i,j,ne,lo,eq⟩,⟨m,n,nz,ly,ey⟩⟩ := persist_both f h r
  obtain ⟨p,hp⟩ := H i j ne
  obtain ⟨q,hq⟩ := H m n nz
  have := bounds hp
  have short : ∀ {x z : ℕ} {t : Piece}, allowed a d u x v z t →
      (d ≤ u+1 ∨ d ≤ v+1) → x+2 ≤ a ∧ z+2 ≤ a := by
    intro x z t ht
    cases t <;> simp only [allowed] at ht <;> omega
  have := short hp
  have := short hq
  omega

#print axioms extract
#print axioms choose_half
end Harborth.Even47.Support
