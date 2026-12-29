import EvenTranslateDefs

/-! #202, Lemma 4. Expand each oriented atom into the two matching cells
of the alternating four-index array. The atom order makes the forward
cells disjoint from all reverse cells. -/
namespace Harborth.EvenStage.OrderOne.Shift
open Finset
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

private def cell (p q : Slot a d 1) (c : K) : Array4 K d a :=
  fun i j k l => if ((i,k),(j,l)) = (p,q) then c else 0

private def expand (J : Coeff K a d 1) : Array4 K d a := fun i j k l =>
  ∑ t, (cell t.val.1 t.val.2 (J t) i j k l + cell t.val.2 t.val.1 (J t) i j k l)

private lemma reverse_ne (t u : Atom a d 1) : t.val ≠ (u.val.2,u.val.1) := by
  rintro eq
  have g := t.property.1
  have r := u.property.1
  rw [eq] at g
  dsimp at g
  omega

private lemma extract (J : Coeff K a d 1) (t : Atom a d 1) :
    expand J t.val.1.1 t.val.2.1 t.val.1.2 t.val.2.2 = J t := by
  unfold expand
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp only [cell,Prod.mk.eta,if_true,if_neg (reverse_ne t t),add_zero]
  intro u _ h
  have ne : t.val ≠ u.val := fun e => h (Subtype.ext e.symm)
  simp only [cell,Prod.mk.eta,if_neg ne,if_neg (reverse_ne t u),add_zero]

private lemma support (J : Coeff K a d 1) (i j : I d) (k l : I a)
    (e : expand J i j k l ≠ 0) :
    orig a d 1 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1) := by
  obtain ⟨t,_,nz⟩ := exists_ne_zero_of_sum_ne_zero e
  rcases t with ⟨⟨⟨f,r⟩,⟨g,s⟩⟩,_,h⟩
  dsimp only [cell] at nz
  split_ifs at nz with u v
  all_goals
    simp only [Prod.mk.injEq] at *
    unfold orig caps at *
    grind

private lemma val_cell (p q : Slot a d 1) (c x y z w : K) :
    val (cell p q c) x y z w = c * (term p x z * term q y w) := by
  rcases p with ⟨i,k⟩
  rcases q with ⟨j,l⟩
  simp [val,cell,Prod.mk.injEq,ite_and,term]
  ring

private lemma evaluated [CharP K 2] (J : Coeff K a d 1) (x y z w : K) :
    val (expand J) x y z w = EvenStage.eval J x z y w := by
  have h (t : Atom a d 1) :
      val (cell t.val.1 t.val.2 (J t)) x y z w +
      val (cell t.val.2 t.val.1 (J t)) x y z w = J t * alt t x z y w := by
    rw [val_cell,val_cell,alt,CharTwo.sub_eq_add,mul_add]
  unfold val expand EvenStage.eval
  simp only [sum_mul,add_mul]
  conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext k; rw [sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [sum_add_distrib]
  exact h t

theorem original [CharP K 2] (J : Coeff K a d 1) (ne : J ≠ 0) :
    ∃ A : Array4 K d a, A ≠ 0 ∧ Alt4 A ∧
      (∀ i j k l, A i j k l ≠ 0 →
        orig a d 1 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1)) ∧
      ∀ x y z w, val A x y z w = EvenStage.eval J x z y w := by
  refine ⟨expand J,?_,⟨?_,?_⟩,support J,evaluated J⟩
  · intro z
    apply ne
    funext t
    rw [← extract J t,z]
    rfl
  · intro i j k l
    refine sum_congr rfl fun t _ => ?_
    simp only [cell,Prod.mk.injEq]
    simp only [and_comm,add_comm]
  · intro i k
    refine sum_eq_zero fun t _ => ?_
    simp only [cell,Prod.mk.injEq,and_comm,CharTwo.add_self_eq_zero]

#print axioms original
end
end Harborth.EvenStage.OrderOne.Shift
