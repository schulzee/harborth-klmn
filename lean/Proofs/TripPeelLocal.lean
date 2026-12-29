import TripCut

namespace Harborth.TripArc.Peel
open Harborth.Upper Harborth.MainConjecture
noncomputable section
variable {l m n a b : ℕ}

def cross (D : Drawing l m n) {a b : ℕ}
    (f : Fin a → Edge l m n) (g : Fin b → Edge l m n) :=
  ∑ i, ∑ j, Cut.score D (f i) (g j)

theorem cross_symm (D : Drawing l m n) {a b : ℕ}
    (f : Fin a → Edge l m n) (g : Fin b → Edge l m n) :
    cross D f g = cross D g f := by
  unfold cross
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Cut.score_symm D _ _

theorem same_row (D : Drawing l m n) (C : Cut l m n a b) (i : Fin a) :
    cross D (fun x => C.edge (i,x)) (fun x => C.edge (i,x)) = 0 := by
  simp [cross,Cut.score,hits,C.independent,Bip.Indep]

private def restrict (C : Cut l m n a b) (r : Fin 3 → Fin a)
    (hr : Function.Injective r) : Cut l m n 3 b where
  v := C.v ∘ Sum.map r id
  inj := C.inj.comp (by
    intro u v h
    cases u <;> cases v <;> simp [hr.eq_iff] at * <;> assumption)
  edge e := C.edge (r e.1,e.2)
  ends_eq e := C.ends_eq (r e.1,e.2)

theorem third (D : Drawing l m n) (C : Cut l m n a b) (i j k : Fin a)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (clean : cross D (fun x => C.edge (i,x)) (fun x => C.edge (j,x)) = 0) :
    z b ≤ cross D (fun x => C.edge (i,x)) (fun x => C.edge (k,x)) +
      cross D (fun x => C.edge (j,x)) (fun x => C.edge (k,x)) := by
  let r : Fin 3 → Fin a := ![i,j,k]
  have hr : Function.Injective r := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [r,ij,ik,jk,ij.symm,ik.symm,jk.symm] at *
  let W := restrict C r hr
  have lower := W.lower D
  rw [Z,show z 3 = 1 by decide,one_mul] at lower
  let f := fun p : Fin a => fun x => C.edge (p,x)
  have eq : 2 * Bip.count (W.draw D) =
      (cross D (f i) (f i) + cross D (f j) (f i) + cross D (f k) (f i)) +
      (cross D (f i) (f j) + cross D (f j) (f j) + cross D (f k) (f j)) +
      (cross D (f i) (f k) + cross D (f j) (f k) + cross D (f k) (f k)) := by
    rw [Cut.double]
    simp only [Cut.block,Fintype.sum_prod_type,Fin.sum_univ_three,Finset.sum_add_distrib]
    rfl
  rw [cross_symm D (f j) (f i),cross_symm D (f k) (f i),cross_symm D (f k) (f j)] at eq
  simp only [f,same_row,clean] at eq
  omega

#print axioms cross_symm
#print axioms third
end
end Harborth.TripArc.Peel
