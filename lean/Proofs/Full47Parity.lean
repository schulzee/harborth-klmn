import Even47Theorems
import ThreeOdd47AllSizes

/-! The three other parity cases are explicit obligations. -/
namespace Harborth.Full47
open TripArc MainConjecture Even47.Parity

def Mixed : Prop := ∀ a b d : ℕ, 4 ≤ a → 4 ≤ b → 4 ≤ d →
  cr (2*a+1) (2*b+1) (2*d) = H (2*a+1) (2*b+1) (2*d)

def Formula : Prop := ∀ l m n : ℕ, 0 < l → 0 < m → 0 < n →
  (∀ D : Ordinary l m n, H l m n ≤ D.cost) ∧ cr l m n = H l m n ∧
  Upper.rectilinear l m n = H l m n

private theorem permute {l m n i j k : ℕ} (p : Reorder i j k l m n)
    (h : cr i j k = H i j k) : cr l m n = H l m n := by
  rw [cr_reorder p,reorder_H p,h]

set_option maxHeartbeats 500000 in
theorem assemble (two : TwoEven47.ExactGrid) (odd : ThreeOdd47.SPo) (mixed : Mixed) : Formula := by
  intro l m n hl hm hn
  suffices h : cr l m n = H l m n by
    refine ⟨fun D => h ▸ D.cr_le_all,h,?_⟩
    exact le_antisymm (Upper.rectilinear_le ..) (h ▸ cr_le_rectilinear ..)
  by_cases sm : min l (min m n) ≤ 7
  · exact (ThreeOdd47.small sm).1
  have split (u : ℕ) : (∃ x, u = 2*x) ∨ Odd u := by
    rcases Nat.even_or_odd u with ⟨x,h⟩|h
    · exact .inl ⟨x,by omega⟩
    · exact .inr h
  rcases split l with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases split m with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
    rcases split n with ⟨c,rfl⟩|⟨c,rfl⟩
  · exact (Even47.even_parts a b c (by omega) (by omega) (by omega)).2.1
  · exact TwoEven47.two_even two (by omega) (by omega) hn
  · exact permute (Or.inr (.inl ⟨rfl,rfl,rfl⟩))
      (TwoEven47.two_even (a:=a) (d:=c) two (by omega) (by omega) hm)
  · exact permute (Or.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))))) (mixed b c a (by omega) (by omega) (by omega))
  · exact permute (Or.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))))
      (TwoEven47.two_even (a:=b) (d:=c) two (by omega) (by omega) hl)
  · exact permute (Or.inr (.inl ⟨rfl,rfl,rfl⟩)) (mixed a c b (by omega) (by omega) (by omega))
  · exact mixed a b c (by omega) (by omega) (by omega)
  · exact (ThreeOdd47.all_of_price odd ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩).1

#print axioms assemble
end Harborth.Full47
