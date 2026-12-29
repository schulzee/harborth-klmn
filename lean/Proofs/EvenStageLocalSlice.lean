import EvenStageLocal
/-! Exact bidegrees of the two projected row strips of a column-first
solution. When the second degree is negative the projection is zero. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d))

def rowCoef (J : Coeff K) (k f g : ℕ) (y : K) :=
  ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    (∑ r, lagrangeWeight G.s r * G.s r ^ (k+e.val)) * J f e g h * y^h.val

lemma row_expansion (J : Coeff K) (k : ℕ) (u v y : K) :
    G.onRows J k u v y = ∑ f : Fin (d+2), ∑ g : Fin (d+2),
      G.rowCoef J k f g y * u^f.val * v^g.val := by
  simp only [onRows,poly,part,Index,Fintype.sum_prod_type,rowCoef,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => by unfold term; ring

lemma row_caps {J : Coeff K} (s : Supported a d J) {k c f g : ℕ} (hc : 1 ≤ c)
    (hk : k+c ≤ a) {y : K} (nz : G.rowCoef J k f g y ≠ 0) :
    f < d ∧ g+c+2 ≤ d := by
  by_contra bad
  apply nz
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun h _ => ?_
  by_cases z : J f e g h = 0
  · simp [z]
  have h := s _ _ _ _ z
  unfold Allowed translated caps trans at h
  dsimp at h
  have he : k+e.val ≤ 2*a-2 := by omega
  rw [((Deg.power (K:=K) _).mono he).sum G.hs G.row,zero_mul,zero_mul]

def Slice (d c : ℕ) (P : K → K → K) :=
  P = 0 ∨ c+2 ≤ d ∧ ∃ Q : BivPoly K (d+c-1) (d-c-2), P = evalBiv Q ∧ ∀ i j, Q i j ≠ 0 → i.val < d

lemma row_slice {J : Coeff K} (s : Supported a d J) {k c : ℕ} (hc : 1 ≤ c)
    (hc' : c ≤ 2) (hk : k+c ≤ a) (y : K) :
    Slice d c (fun u v => G.onRows J k u v y) := by
  by_cases h : c+2 ≤ d
  · right
    let i : Fin (d+c-1+1) → Fin (d+2) := Fin.castLE (by omega)
    let j : Fin (d-c-2+1) → Fin (d+2) := Fin.castLE (by omega)
    have hi : Function.Injective i := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=d+2)) e)
    have hj : Function.Injective j := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=d+2)) e)
    refine ⟨h,fun f g => G.rowCoef J k f g y,?_,fun _ _ nz => (G.row_caps s hc hk nz).1⟩
    funext u v
    rw [G.row_expansion]
    symm
    unfold evalBiv
    apply Fintype.sum_of_injective i hi
    · intro f out
      apply Finset.sum_eq_zero
      intro g _
      have z : G.rowCoef J k f g y = 0 := by
        by_contra nz
        have := G.row_caps s hc hk nz
        exact out ⟨⟨f.val,by omega⟩,rfl⟩
      rw [z,zero_mul,zero_mul]
    intro f
    apply Fintype.sum_of_injective j hj
    · intro g out
      have z : G.rowCoef J k (i f) g y = 0 := by
        by_contra nz
        have := G.row_caps s hc hk nz
        exact out ⟨⟨g.val,by omega⟩,rfl⟩
      rw [z,zero_mul,zero_mul]
    exact fun _ => rfl
  left
  funext u v
  rw [G.row_expansion]
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
  have z : G.rowCoef J k f g y = 0 := by
    by_contra nz
    have := G.row_caps s hc hk nz
    omega
  rw [z,zero_mul,zero_mul]

#print axioms row_slice
end
end Harborth.EvenScalar.Grid
