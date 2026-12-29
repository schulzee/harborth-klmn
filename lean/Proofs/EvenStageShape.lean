import EvenStageForms

/-! Card 202, §4. Build the initial triangular coefficient arrays
directly from a half, and combine the stage results. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Tri Polynomial
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d N r s : ℕ}

def scalar (A : Half K a d) (x : K) (m : Pair a d) :=
  A m * x ^ (m.1.2.val+m.2.2.val)
def coeffRow (A : Half K a d) (x : K) : Tri K (2*d) := fun i j =>
  ∑ m, scalar A x m * (single m.1.1.val m.2.1.val i j + single m.2.1.val m.1.1.val i j)

omit [CharP K 2] in
lemma row_value (hd : 2 ≤ d) (A : Half K a d) (x u v : K) :
    value (coeffRow A x) u v = part A u x v x + part A v x u x := by
  simp only [value,coeffRow,Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  rw [part_expand,part_expand,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  trans scalar A x m * (value (single (n:=2*d) m.1.1.val m.2.1.val) u v +
    value (single (n:=2*d) m.2.1.val m.1.1.val) u v)
  · simp only [value,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [single_val (by omega) (by omega),single_val (by omega) (by omega)]
  unfold scalar basis mono
  rw [pow_add]; ring

omit [CharP K 2] in
lemma row_bounds {A : Half K a d} (ha : supported A) (x : K) (i j : Fin (2*d))
    (ne : coeffRow A x i j ≠ 0) :
    i.val+j.val+2 ≤ 2*d ∧ i.val < d+1 ∧ j.val < d+1 := by
  obtain ⟨m,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have good := ha m (by intro e; simp [scalar,e] at h)
  by_cases z : i.val = m.1.1.val ∧ j.val = m.2.1.val
  · unfold OrderOne.good at good; omega
  by_cases y : i.val = m.2.1.val ∧ j.val = m.1.1.val
  · unfold OrderOne.good at good; omega
  simp [single,z,y] at h

lemma start (hd : 2 ≤ d) (x : Fin (2*a) → K) {W : Func K}
    {A : Half K a d} (rep : Represents A W) (J : Table K r s)
    (eq : ∀ b u v, W u (x b) v (x b) = evalBiv (row J (x b)) u v) :
    Start 1 x d J := by
  refine ⟨fun b => coeffRow A (x b),?_,?_,?_,?_,?_⟩
  · intro b i j
    exact Finset.sum_congr rfl fun m _ => by simp [single,and_comm,add_comm]
  · intro b i
    exact Finset.sum_eq_zero fun m _ => by simp [single,and_comm,char2_add_self]
  · exact fun _ i j ne => (row_bounds rep.1 _ i j ne).1
  · exact fun _ i j ne => (row_bounds rep.1 _ i j ne).2
  · intro b u v
    rw [← eq,rep.2,row_value hd]

theorem input_of_forms [Infinite K] (ha : 2 ≤ a) (hd : 2 ≤ d)
    (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))
    (axes : ∀ k l p q, Axis D.x D.u k l × Axis D.u D.x p q)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {W : ℕ → Func K} {A : ℕ → Strip K a d} (forms : Forms N W A)
    (hc : Crossed D (W 0)) (keys : InitialKeys a d (Ftest D b c (W 0)))
    (J : Table K r s) (deg : ∀ i j, ((J i j).eval X).natDegree < 2*a)
    (eq : ∀ t u v, W N u (D.x t) v (D.x t) = evalBiv (row J (D.x t)) u v) :
    Input N (D.tournaments adj) D.x D.u J := by
  obtain ⟨_,rep,_⟩ := forms.2.2 N le_rfl
  exact ⟨deg,start hd D.x rep J eq,Pmask D b c,Vmask D b,W,A,binary_mask D b c,
    forms.1,forms.2.1,keys,all_squares D b c ha hd axes ho adj forms hc keys,eq⟩

#print axioms input_of_forms
end
end Harborth.EvenStage.OrderOne

