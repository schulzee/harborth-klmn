import TripPeelCount

/-! The three-leaf restriction for weighted peeling. Restrict columns
first, then apply the three-row cut bound to the resulting K₃,₃. -/
namespace Harborth.TripArc.Peel
open Harborth.Upper Harborth.MainConjecture Cut Finset
open scoped Classical
noncomputable section
variable {l m n : ℕ}

def g (D : Drawing l m n) (u v w : Fin n) (i j : Fin (l+m)) :=
  score D (star u i) (star w j) + score D (star v i) (star w j)

private def columns (r : Fin 3 → Fin (l+m)) (hr : Function.Injective r) :
    Cut l m n n 3 where
  v := cutC.v ∘ Sum.map id r
  inj := cutC.inj.comp (by
    intro u v h
    cases u <;> cases v <;> simp [hr.eq_iff] at * <;> assumption)
  edge e := star e.1 (r e.2)
  ends_eq e := cutC.ends_eq (e.1,r e.2)

theorem triple (D : Drawing l m n) (u v w : Fin n)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (clean : cross D (star u) (star v) = 0)
    (i j k : Fin (l+m)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    1 ≤ g D u v w i j + g D u v w j i + g D u v w i k + g D u v w k i +
      g D u v w j k + g D u v w k j := by
  let r : Fin 3 → Fin (l+m) := ![i,j,k]
  have hr : Function.Injective r := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [r,ij,ik,jk,ij.symm,ik.symm,jk.symm] at *
  have clear (x y : Fin (l+m)) : score D (star u x) (star v y) = 0 := by
    unfold cross at clean
    exact sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)
      |>.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp clean x (mem_univ _)) y (mem_univ _)
  have diag (v : Fin n) (x : Fin (l+m)) : score D (star v x) (star w x) = 0 := by
    simp [score,star,hits,cutC.independent,Bip.Indep]
  have h := third D (columns r hr) u v w uv uw vw (by simp [cross,columns,clear])
  rw [show z 3 = 1 by decide] at h
  simp only [cross,columns,Fin.sum_univ_three,diag] at h
  simp only [show r 0 = i from rfl,show r 1 = j from rfl,show r 2 = k from rfl] at h
  unfold g
  omega

#print axioms triple
end
end Harborth.TripArc.Peel
