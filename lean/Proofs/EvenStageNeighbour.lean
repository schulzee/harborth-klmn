import EvenStageCriterion
/-! Card 202, Theorem C. A common uncrossed neighbour makes the
mask of a crossing star equal to the old rotation modulo two functions.
A split of the row stars gives such neighbours simultaneously. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d m n : ℕ}

def four (K : Type) [Field K] (r k : Fin m) (i o : Fin n) : EdgeVec K m n :=
  unit r i - unit r o - (unit k i - unit k o)

lemma four_closed (r k : Fin m) (i o : Fin n) : cyclic (four K r k i o) := by
  constructor <;> intro x <;> simp [four,unit,ite_and,Finset.sum_sub_distrib,Finset.sum_ite_irrel]

def ClearStar (M : Pairing K m n) (r b : Fin m) := ∀ i j, i ≠ j → M r i b j = 0

lemma neighbour {M : Pairing K m n} (ho : orthogonal M) (r k b : Fin m) (o : Fin n)
    (x : ClearStar M k b) (y : ClearStar M k r) :
    ∃ A B : Fin n → K, ∀ i j, i ≠ j → M r i b j = M r i r j + A i + B j := by
  let C := fun i j => M r i b j - M r i r j - (M k i b j - M k i r j)
  refine ⟨fun i => C i o,fun j => C o j - C o o,?_⟩
  intro i j ne
  have e := ho _ _ (four_closed r k i o) (four_closed b r j o)
  have left (U : EdgeVec K m n) :
      bil M (four K r k i o) U = bil M (unit r i) U - bil M (unit r o) U -
        (bil M (unit k i) U - bil M (unit k o) U) := by
    simp [bil,four,sub_mul,Finset.sum_sub_distrib]
  rw [left] at e
  simp only [unit_bil,four,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] at e
  simp [unit,ite_and,mul_ite,Finset.sum_ite_irrel] at e
  have eq : C i j = C i o + (C o j - C o o) := by
    unfold C
    linear_combination e
  rw [add_assoc,← eq]
  simp [C,x i j ne,y i j ne]

variable [CharP K 2] {D : Data K (2*a) (2*d)}
def OrderedAt (D : Data K (2*a) (2*d)) (adj : Adjacency D.matrix) (r : Fin (2*a)) :=
  ∃ o : Equiv.Perm (Fin (2*d)), ∀ i j,
    (D.tournaments adj r).adj (o i) (o j) = if i<j then 1 else 0

theorem orders_of_neighbour (hd : 0 < d) (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (r : Fin (2*a)) (order : OrderedAt D adj r)
    (I : Finset (Fin (2*a))) (thin : I.card ≤ a+1)
    (out : ∀ b ∉ I, ClearStar D.matrix r b)
    (common : ∀ b ∈ I, r ≠ b → ∃ k, ClearStar D.matrix k b ∧ ClearStar D.matrix k r) :
    Nonempty (RowOrders (OrderOne.Vmask D r)) := by
  obtain ⟨o,ord⟩ := order
  let T := D.tournaments adj r
  let L := fun b => if b ∈ I then (orderedEntry T : Fin (2*d) → Fin (2*d) → K) else 0
  refine ⟨⟨I,thin,L,?_,fun b hb => by simp [L,hb],
    fun b hb => ⟨T,o,by simp [L,hb],ord⟩⟩⟩
  intro b
  by_cases hb : b ∈ I
  · have eq (i j) (ne : i ≠ j) : L b i j = D.matrix r i r j := by
      simp only [L,hb,if_true,orderedEntry,T,Data.tournaments,if_neg ne,Data.matrix]
      split <;> simp
    by_cases h : r=b
    · subst b
      exact ⟨0,0,fun i j ne => by simp [OrderOne.Vmask,eq i j ne]⟩
    obtain ⟨k,x,y⟩ := common b hb h
    obtain ⟨A,B,e⟩ := neighbour ho r k b ⟨0,by omega⟩ x y
    exact ⟨A,B,fun i j ne => by rw [eq i j ne]; exact e i j ne⟩
  exact ⟨0,0,fun i j ne => by simp [OrderOne.Vmask,L,hb,out b hb i j ne]⟩

def GoodStar (D : Data K (2*a) (2*d)) (adj : Adjacency D.matrix) :=
  ∃ r, OrderedAt D adj r ∧ ∃ I : Finset (Fin (2*a)), I.card ≤ a+1 ∧
    (∀ b ∉ I, ClearStar D.matrix r b) ∧
    ∀ b ∈ I, r ≠ b → ∃ k, ClearStar D.matrix k b ∧ ClearStar D.matrix k r

theorem good_of_split (adj : Adjacency D.matrix) (order : ∀ r, OrderedAt D adj r)
    (I : Finset (Fin (2*a))) (someI : I.Nonempty) (someJ : Iᶜ.Nonempty)
    (clear : ∀ i ∈ I, ∀ j ∉ I, ClearStar D.matrix i j) : GoodStar D adj := by
  have flip {r b : Fin (2*a)} (ne : r ≠ b) (h : ClearStar D.matrix r b) :
      ClearStar D.matrix b r := by
    intro i j ij
    have e := adj r j b i
    simpa [h j i ij.symm,ne,ij.symm] using e
  obtain ⟨r,hr⟩ := someI
  obtain ⟨t,ht⟩ := someJ
  rw [Finset.mem_compl] at ht
  by_cases small : I.card ≤ a
  · refine ⟨r,order r,I,by omega,clear r hr,?_⟩
    intro b hb _
    exact ⟨t,flip (by rintro rfl; contradiction) (clear b hb t ht),
      flip (by rintro rfl; contradiction) (clear r hr t ht)⟩
  refine ⟨t,order t,Iᶜ,by rw [Finset.card_compl,Fintype.card_fin]; omega,?_,?_⟩
  · intro b hb
    simp only [Finset.mem_compl,not_not] at hb
    exact flip (by rintro rfl; contradiction) (clear b hb t ht)
  intro b hb _
  exact ⟨r,clear r hr b (Finset.mem_compl.mp hb),clear r hr t ht⟩

section Original
variable (ha : 3 ≤ a) (hd : 3 ≤ d)
variable {E : Data (Joint (2*a) (2*d)) (2*a) (2*d)}
variable (hx : E.x = rows _ _) (hu : E.u = cols _ _)
variable (ho : orthogonal E.matrix) (adj : Adjacency E.matrix)
variable {P : Pairing (Joint (2*a) (2*d)) (2*a) (2*d)} (hp : Path P)
local instance neighbourTwo (m n : ℕ) : CharP (Joint m n) 2 := charP_genField_zmod2 (m+n)
include ha hd hx hu ho adj hp

theorem theorem_C_good (nice : GoodStar E adj ∨ GoodStar E.transpose (adj_dual adj)) :
    (E.along P).space a d 2 0 = ⊥ := by
  rcases nice with ⟨r,order,I,thin,out,common⟩|⟨t,order,I,thin,out,common⟩
  · obtain ⟨R⟩ := orders_of_neighbour (by omega) ho adj r order I thin out common
    exact theorem_C_row ha hd hx hu ho adj hp r R
  obtain ⟨R⟩ := orders_of_neighbour (by omega) (orth_dual ho) (adj_dual adj) t order I thin out common
  exact theorem_C_col ha hd hx hu ho adj hp t R
end Original
#print axioms orders_of_neighbour
#print axioms good_of_split
#print axioms theorem_C_good
end
end Harborth.EvenScalar.Grid
