import BundleAllStrips

/-! Card 160, Theorem 5(c), without a translation. Adapt the coordinate
expansion from EvenGeneralOriginal to signed atoms over any field. -/
namespace Harborth.EvenStage.BundleAll.Original
open Finset OrderOne OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {a d o : ℕ}

private def cell (p q : Slot a d (o+1)) (c : K) : Array4 K (d+o) (a+o) :=
  fun i j k l => if ((i,k),(j,l)) = (p,q) then c else 0

def expand (J : Coeff K a d (o+1)) : Array4 K (d+o) (a+o) := fun i j k l =>
  ∑ t, (cell t.val.1 t.val.2 (J t) i j k l - cell t.val.2 t.val.1 (J t) i j k l)

private lemma reverse_ne (t u : Atom a d (o+1)) : t.val ≠ (u.val.2,u.val.1) := by
  rintro eq
  have g := t.property.1
  have r := u.property.1
  rw [eq] at g
  dsimp at g
  omega

lemma extractAtom (J : Coeff K a d (o+1)) (t : Atom a d (o+1)) :
    expand J t.val.1.1 t.val.2.1 t.val.1.2 t.val.2.2 = J t := by
  unfold expand
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp only [cell,Prod.mk.eta,if_true,if_neg (reverse_ne t t),sub_zero]
  intro u _ h
  have ne : t.val ≠ u.val := fun e => h (Subtype.ext e.symm)
  simp only [cell,Prod.mk.eta,if_neg ne,if_neg (reverse_ne t u),sub_zero]

lemma support (J : Coeff K a d (o+1)) (i j : I (d+o)) (k l : I (a+o))
    (e : expand J i j k l ≠ 0) :
    orig a d (o+1) ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1) := by
  obtain ⟨t,_,nz⟩ := exists_ne_zero_of_sum_ne_zero e
  rcases t with ⟨⟨⟨f,r⟩,⟨g,s⟩⟩,_,h⟩
  dsimp only [cell] at nz
  split_ifs at nz with u v
  all_goals
    simp only [Prod.mk.injEq] at *
    unfold orig caps at *
    grind

private lemma val_cell (p q : Slot a d (o+1)) (c x y z w : K) :
    val (cell p q c) x y z w = c * (term p x z * term q y w) := by
  rcases p with ⟨i,k⟩
  rcases q with ⟨j,l⟩
  simp [Shift.val,cell,Prod.mk.injEq,ite_and,term]
  ring

lemma evaluated (J : Coeff K a d (o+1)) (x y z w : K) :
    val (expand J) x y z w = EvenStage.eval J x z y w := by
  have h (t : Atom a d (o+1)) :
      val (cell t.val.1 t.val.2 (J t)) x y z w -
      val (cell t.val.2 t.val.1 (J t)) x y z w = J t * alt t x z y w := by
    rw [val_cell,val_cell,alt,mul_sub]
  unfold Shift.val expand EvenStage.eval
  simp only [sum_mul,sub_mul]
  conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext k; rw [sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [sum_sub_distrib]
  exact h t

lemma expanded_alt [CharP K 2] (J : Coeff K a d (o+1)) : Alt4 (expand J) := by
  constructor
  · intro i j k l
    refine sum_congr rfl fun t _ => ?_
    simp only [CharTwo.sub_eq_add,cell,Prod.mk.injEq]
    simp only [and_comm,add_comm]
  · intro i k
    refine sum_eq_zero fun t _ => ?_
    simp only [CharTwo.sub_eq_add,cell,Prod.mk.injEq,and_comm,CharTwo.add_self_eq_zero]


lemma expand_caps (J : Coeff K a d (o+1)) :
    SumCaps a d (o+1) (switch (expand J)) := by
  intro i j k l nz
  exact (support J k l i j nz).1

theorem cross_zero {r s N M : ℕ} {D : Data K r s} (U : Bundle D N) (V : Bundle D.transpose M)
    {J : Coeff K a d (o+1)} (cross : D.Cross J)
    (la : o+1 < a) (ld : o+1 < d)
    (nr : 3*a+min (o+1) (d-2) ≤ 2*N) (nc : 3*d+min (o+1) (a-2) ≤ 2*M)
    (sides : 2*a+2*d ≤ U.sides.size + V.sides.size + 1) : J = 0 := by
  have cr : Crossing D (switch (expand J)) := by
    intro p i q j hp hi z
    rw [swap_val,evaluated]
    exact cross _ _ _ _ hp hi z
  obtain ⟨row,col⟩ := sum_bounds (expand_caps J)
  have z := both U V cr row col (by omega) (by omega) nr nc sides
  funext t
  rw [← extractAtom J t]
  exact congrFun (congrFun (congrFun (congrFun z t.val.1.2) t.val.2.2) t.val.1.1) t.val.2.1

theorem pole_zero {r s N M L : ℕ} {D : Data K r s} (U : Bundle D N) (V : Bundle D.transpose M)
    (pos : 0 < L) (la : L < a) (ld : L < d)
    (nr : 3*a+min L (d-2) ≤ 2*N) (nc : 3*d+min L (a-2) ≤ 2*M)
    (sides : 2*a+2*d ≤ U.sides.size + V.sides.size + 1) (b : ℕ) :
    D.space a d L b = ⊥ := by
  cases L with
  | zero => omega
  | succ o =>
    apply eq_bot_iff.mpr
    intro J mem
    exact cross_zero U V (J:=J) mem.1 la ld nr nc sides

#print axioms cross_zero
#print axioms pole_zero
end
end Harborth.EvenStage.BundleAll.Original
