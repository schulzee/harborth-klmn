import EvenTranslateStage

/-! #202, Lemma 4 at order two. Expand each oriented atom into the two matching cells
of the alternating four-index array. The atom order makes the forward
cells disjoint from all reverse cells. This gives an injection on the entire solution space. -/
namespace Harborth.EvenStage.OrderOne.Shift
open Finset
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

private def cell (p q : Slot a d 2) (c : K) : Array4 K (d+1) (a+1) :=
  fun i j k l => if ((i,k),(j,l)) = (p,q) then c else 0

private def expand (J : Coeff K a d 2) : Array4 K (d+1) (a+1) := fun i j k l =>
  ∑ t, (cell t.val.1 t.val.2 (J t) i j k l + cell t.val.2 t.val.1 (J t) i j k l)

private lemma reverse_ne (t u : Atom a d 2) : t.val ≠ (u.val.2,u.val.1) := by
  rintro eq
  have g := t.property.1
  have r := u.property.1
  rw [eq] at g
  dsimp at g
  omega

private lemma extractAtom (J : Coeff K a d 2) (t : Atom a d 2) :
    expand J t.val.1.1 t.val.2.1 t.val.1.2 t.val.2.2 = J t := by
  unfold expand
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp only [cell,Prod.mk.eta,if_true,if_neg (reverse_ne t t),add_zero]
  intro u _ h
  have ne : t.val ≠ u.val := fun e => h (Subtype.ext e.symm)
  simp only [cell,Prod.mk.eta,if_neg ne,if_neg (reverse_ne t u),add_zero]

private lemma support (J : Coeff K a d 2) (i j : I (d+1)) (k l : I (a+1))
    (e : expand J i j k l ≠ 0) :
    orig a d 2 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1) := by
  obtain ⟨t,_,nz⟩ := exists_ne_zero_of_sum_ne_zero e
  rcases t with ⟨⟨⟨f,r⟩,⟨g,s⟩⟩,_,h⟩
  dsimp only [cell] at nz
  split_ifs at nz with u v
  all_goals
    simp only [Prod.mk.injEq] at *
    unfold orig caps at *
    grind

private lemma val_cell (p q : Slot a d 2) (c x y z w : K) :
    val (cell p q c) x y z w = c * (term p x z * term q y w) := by
  rcases p with ⟨i,k⟩
  rcases q with ⟨j,l⟩
  simp [val,cell,Prod.mk.injEq,ite_and,term]
  ring

private lemma evaluated [CharP K 2] (J : Coeff K a d 2) (x y z w : K) :
    val (expand J) x y z w = EvenStage.eval J x z y w := by
  have h (t : Atom a d 2) :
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

private lemma expanded_alt [CharP K 2] (J : Coeff K a d 2) : Alt4 (expand J) := by
  constructor
  · intro i j k l
    refine sum_congr rfl fun t _ => ?_
    simp only [cell,Prod.mk.injEq]
    simp only [and_comm,add_comm]
  · intro i k
    refine sum_eq_zero fun t _ => ?_
    simp only [cell,Prod.mk.injEq,and_comm,CharTwo.add_self_eq_zero]


private def expandLin : Coeff K a d 2 →ₗ[K] Array4 K (d+1) (a+1) where
  toFun := expand
  map_add' := by
    intro J U
    funext i j k l
    simp only [expand,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold cell
    split_ifs <;> abel
  map_smul' := by
    intro c J
    funext i j k l
    simp only [expand,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold cell
    split_ifs <;> ring

private theorem expandInj : Function.Injective (expandLin (K:=K) (a:=a) (d:=d)) := by
  intro J U e
  funext t
  rw [← extractAtom J t,← extractAtom U t]
  exact congrFun (congrFun (congrFun (congrFun e _) _) _) _

private lemma keySum_two (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))
    (J : Coeff K a d 2) (r t k l : ℕ) :
    keySum D b c (EvenStage.eval J) r t k l = (D.along (root b c)).key J r t k l := by
  simp only [keySum,Ix,Fintype.sum_prod_type,ku,Data.key,moment,Data.strip,
    Data.along,Data.replaceLift,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem rank_original [CharP K 2] (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d)) :
    Module.finrank K ((D.along (root b c)).space a d 2 0) ≤
    Module.finrank K (stage D b c (fun i j k l =>
      orig a d 2 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1))) := by
  let S := (D.along (root b c)).space a d 2 0
  let T := stage D b c (fun i j k l =>
    orig a d 2 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1))
  have mem (J : S) : expandLin J.val ∈ T := by
    refine ⟨support J.val,expanded_alt J.val,?_⟩
    change Tests D b c (fun u s v y => val (expand J.val) u v s y)
    rw [show (fun u s v y => val (expand J.val) u v s y) = EvenStage.eval J.val by
      funext u s v y; exact evaluated J.val u v s y]
    refine ⟨J.property.1,?_⟩
    intro m hm r t k l hr ht hk hl
    rw [keySum_two]
    exact J.property.2 m hm r t k l hr ht hk hl
  let f : S →ₗ[K] T := (expandLin.comp S.subtype).codRestrict T mem
  have hi : Function.Injective f := by
    intro J U e
    exact Subtype.ext (expandInj (congrArg Subtype.val e))
  exact LinearMap.finrank_le_finrank_of_injective hi

#print axioms rank_original
end
end Harborth.EvenStage.OrderOne.Shift
