import TwoEven47EndDivisionRead
/-! R95 Proposition 8.3, Step 3. Join both parts of the expansion (8.12). -/
namespace Harborth.TwoEven47.Inject.Division
open MvPolynomial Finset
open Harborth.Even47 (B1 K A s u weight velocity)
open Harborth.Even47.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000
variable {H : Ready G T J}

lemma patch_series (h : ∀ k < i, Valid H k)
    (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) (r : ℕ) :
    M G (shift T r * patch H i) =
      test G T (r+i+1) (center T J) +
      ∑ l ∈ range i, coeffTest G T (r+1+l+1) (i-(l+1)) := by
  induction i generalizing r with
  | zero =>
    rw [patch_move h hs hd,patch_zero,sum_range_zero,add_zero,Nat.add_zero]
    exact read_split H.toRegular _ (outer_split (outer_t H.cen)) H.cen (py_bar _ _)
  | succ i ih =>
    have v := h i (by omega)
    have q := move H.toRegular (r+1) _ (d_outer H.toRegular i)
    rw [← alt] at q
    rw [patch_move h hs hd,mul_comm xi,mul_assoc,patch_step v,mul_add,map_add,
      q,read_alt H.toRegular _ i (d_outer H.toRegular _) (py_bar _ _),
      ih (fun k hk => h k (by omega)) v.symm v.diag (r+1),sum_range_succ',
      Nat.add_zero,Nat.add_sub_cancel,show r+1+i=r+(i+1) by omega,add_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
    refine sum_congr rfl fun l _ => ?_
    rw [show r+1+1+l = r+1+(l+1) by omega,show i+1-(l+1+1)=i-(l+1) by omega]

theorem column_series (h : ∀ r ≤ j, Valid H r) (k : ℕ) :
    col G (term H j * totalY T k) =
      col G (J * (xi * totalY T (k+(j+1)))) +
        ∑ r ∈ range (j+1), coeffTest G T (r+1) (k+(j+1)-(r+1)) := by
  induction j generalizing k with
  | zero =>
    rw [column_step (h 0 le_rfl),term_zero,col_py,sum_range_one,Nat.add_sub_cancel]
  | succ j ih =>
    have v := h j (by omega)
    rw [column_step (h _ le_rfl),← mul_assoc,mul_comm (term H _),← v.eq,
      ih (fun r hr => h r (by omega)) (k+1),sum_range_succ _ (j+1),add_assoc (col G _),
      show k+1+(j+1)=k+(j+1+1) by omega,Nat.add_sub_cancel]


theorem expansion (H : Ready G T J) : Expansion H := by
  intro j h hd
  change col G (mono 0 1 1 0 * (term H (j+1))^2) =
    col G (J * (xi * X 3 * shift T (2*(j+1)))) + test G T (2*(j+1)) (center T J) +
    ∑ r ∈ range (2*(j+1)), coeffTest G T (r+1) (2*(j+1)-(r+1))
  rw [completion h hd,column_series h,patch_series (fun r hr => h r (by omega))
    (h j le_rfl).next_symm hd,two_mul,sum_range_add _ (j+1) (j+1),
    show j+(j+1)+1=j+1+(j+1) by omega,totalY,← mul_assoc xi,add_add_add_comm]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  refine sum_congr rfl fun r _ => ?_
  rw [show j+1+(j+1)-(j+1+r+1)=j+1-(r+1) by omega]

#print axioms alternation
#print axioms expansion
end
end Harborth.TwoEven47.Inject.Division
