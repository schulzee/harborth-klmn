import EvenScalarDouble
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}
def line (n : ℕ) (u : ℕ → K) (v : K) := ∑ j : Fin n, u j.val * v^j.val

theorem line_cut {m n : ℕ} (mn : m ≤ n) (u : ℕ → K) (v : K)
    (z : ∀ j ≥ m, u j = 0) : line n u v = line m u v := by
  unfold line
  rw [Fin.sum_univ_eq_sum_range (fun j => u j * v^j),
    Fin.sum_univ_eq_sum_range (fun j => u j * v^j)]
  symm
  apply Finset.sum_subset (Finset.range_mono mn)
  intro j _ nj
  rw [z j (by simp at nj; omega),zero_mul]

theorem line_add (n : ℕ) (u w : ℕ → K) (v : K) :
    line n (fun j => u j + w j) v = line n u v + line n w v := by
  simp only [line,add_mul,Finset.sum_add_distrib]

theorem line_step {n : ℕ} (hn : 0 < n) (u w : ℕ → K) (v : K)
    (cap : w (n-1) = 0) (z : u 0 = 0) (step : ∀ j, u (j+1) = w j) :
    line n u v = v * line n w v := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel] at cap
    unfold line
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun j : Fin (n+1) => w j.val * v^j.val)]
    simp only [Fin.val_zero,z,zero_mul,zero_add,Fin.val_succ,step,Fin.val_castSucc,
      Fin.val_last,cap,add_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem line_part (J : Coeff K) (p : ℕ) (x v : K) :
    line (d+2) (onDiag a J x p) v = part a d J p x v x := by
  simp only [line,onDiag,part,Fintype.sum_prod_type,term,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun h _ => by ring

variable [CharP K 2]
theorem line_rec {n : ℕ} (hn : 0 < n) (u w t : ℕ → K) (v : K)
    (cap : t (n-1) = 0) (z : w 0 = u 0) (step : ∀ j, w (j+1) = u (j+1) + t j) :
    line n u v = line n w v + v * line n t v := by
  have h := line_step hn (fun j => w j + u j) t v cap (by rw [z,CharTwo.add_self_eq_zero])
    (fun j => by rw [step,add_right_comm,CharTwo.add_self_eq_zero,zero_add])
  rw [line_add] at h
  rw [← h,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem line_first (s : StageCaps a d i J) (x v : K) (p : ℕ) (sym : ∀ r t, onQ a d J x r t = onQ a d J x t r) :
    part a d J (p+1) x v x =
      line (d+2) (onQ a d J x p) v + v * line (d+2) (onQ a d J x (p+1)) v := by
  rw [← line_part]
  apply line_rec (by omega)
  · rw [sym]; by_contra nz; have := onQ_cap s nz; omega
  · have q0 (e h : ℕ) : Q d J p 0 e h = J (p+1) e 0 h := by
      unfold Q
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp
      intro j _ ne; simp [ne]
    simp only [onQ,onDiag,q0]
  exact fun j => onQ_rec s x p j

variable {G : Grid K (2*a) (2*d)}
theorem RowAlt.line_second (t : G.RowAlt J) (s : StageCaps a d i J)
    (r : Fin (2*a)) (v : K) (p : ℕ) :
    line (d+2) (onQ a d J (G.s r) (p+1)) v =
      rowQ d (G.nextRows J) r p v + v * rowQ d (G.nextRows J) r (p+1) v := by
  have eq (j : ℕ) : rowQ d (G.nextRows J) r j v = line (d+2) (G.nextRows J r j) v := by
    symm
    apply line_cut (m := d) (by omega)
    intro q hq
    by_contra z; have := (t.support s).cap _ _ _ z; omega
  rw [eq,eq]
  apply line_rec (by omega)
  · by_contra nz; have := (t.support s).cap _ _ _ nz; omega
  · simp [nextRows,quotient]
  exact quotient_succ _ p

#print axioms RowAlt.line_second
end
end Harborth.EvenScalar.Grid
