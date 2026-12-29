import ThreeOdd47TransferCompletionTest

/-! R96 (8.9). The two triangular expansions give the complete convolution. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

def coeffTest (G : B1 a b 1) (S : System a b) (r i : ℕ) :=
  M G (totalX S r * alt (totalD S i))

theorem patch_series (m : Move H) (h : ∀ k < i, Valid H k)
    (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) (r : ℕ) :
    M G (totalX S r * patch H i) =
      ∑ l ∈ range i, coeffTest G S (r+1+l) (i-(l+1)) := by
  induction i generalizing r with
  | zero => simp [patch_zero]
  | succ i ih =>
    have v := h i (by omega)
    rw [patch_move m h hs hd,mul_comm xi,mul_assoc,patch_step v,mul_add,map_add,
      split_read H,ih (fun k hk => h k (by omega)) v.symm v.diag (r+1),sum_range_succ',
      Nat.add_zero,Nat.add_sub_cancel,show M G (totalX S (r+1) * alt (totalD S i)) =
        coeffTest G S (r+1) i by rfl]
    refine congrArg (fun z : K a b => z + coeffTest G S (r+1) i) ?_
    refine sum_congr rfl fun l _ => ?_
    rw [show r+1+1+l = r+1+(l+1) by omega,show i+1-(l+1+1)=i-(l+1) by omega]

theorem column_step (v : Valid H i) (k : ℕ) :
    fold (col G) (term H i * totalY S k) =
      fold (col G) (term H i * (xi * totalY S (k+1))) + coeffTest G S i k := by
  have m : totalD S k ∈ span a b (fun x y s t => x≤a ∧ y≤b ∧ s≤a ∧ t≤b) :=
    span_mono (by intros; omega) (D_mem H _)
  rw [mul_comm,← col_py G (totalY S k),totalY_step H 0,← py_xi,add_mul,map_add,col_py,col_py,
    mul_comm (totalD S _),col_read v m,add_comm,mul_comm (xi * _)]
  rfl

theorem column_series (h : ∀ r ≤ j, Valid H r) (k : ℕ) :
    fold (col G) (term H j * totalY S k) =
      fold (col G) (S.J * (xi * totalY S (k+(j+1)))) +
        ∑ r ∈ range (j+1), coeffTest G S r (k+(j+1)-(r+1)) := by
  induction j generalizing k with
  | zero =>
    rw [column_step (h 0 le_rfl),term_zero,col_py,sum_range_one,Nat.add_sub_cancel]
  | succ j ih =>
    have v := h j (by omega)
    rw [column_step (h _ le_rfl),← mul_assoc,mul_comm (term H _),← v.eq,
      ih (fun r hr => h r (by omega)) (k+1),sum_range_succ _ (j+1),add_assoc (fold (col G) _),
      show k+1+(j+1)=k+(j+1+1) by omega,Nat.add_sub_cancel]

theorem expansion (P : Prepared G S) (m : Move P.kind) (j : ℕ)
    (h : ∀ r ≤ j, Valid P.kind r) (hd : px 0 (term P.kind (j+1)) = 0) :
    fold (col G) (mono 0 1 1 0 * (term P.kind (j+1))^2) =
      fold (col G) (S.J * (xi * totalY S (2*(j+1)))) +
        ∑ r ∈ range (2*(j+1)), M G (totalX S r *
          (totalD S (2*(j+1)-(r+1)) + rho (totalD S (2*(j+1)-(r+1))))) := by
  rw [completion h hd,column_series h,patch_series m (fun r hr => h r (by omega))
    (h j le_rfl).next_symm hd,two_mul,sum_range_add _ (j+1) (j+1),add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  refine sum_congr rfl fun r _ => ?_
  rw [show j+1+(j+1)-(j+1+r+1)=j+1-(r+1) by omega]
  rfl

#print axioms expansion

end
end Harborth.ThreeOdd47.Slot.First
