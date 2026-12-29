import EightDefs
import EvenTranslateLead
/-! The order-two atom expansion from EvenTranslateOrigTwo, with its
coefficient-level interface exposed for odd row counts. -/
namespace Harborth.EvenStage.Eight.Original
open OrderOne.Shift
open Finset hiding val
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


variable [CharP K 2]
/-- Order-two expansion before either axis shift. -/
theorem encode (J : Coeff K a d 2) (ne : J ≠ 0) :
    ∃ A : Array4 K (d+1) (a+1), A ≠ 0 ∧ Alt4 A ∧
      (∀ i j k l, A i j k l ≠ 0 → orig a d 2 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1)
        ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1)) ∧
      ∀ u s v y, val A u v s y = EvenStage.eval J u s v y := by
  refine ⟨expand J,?_,expanded_alt J,support J,fun _ _ _ _ => evaluated J _ _ _ _⟩
  intro h
  apply ne
  funext t
  rw [← extractAtom J t,h]
  rfl

omit [CharP K 2] in
private lemma shift_bound {J : Coeff K a 4 2} {i j : I 5} {k l : I (a+1)}
    (src : Source (OrderOne.Shift.switch (expand J)) k l i j) :
    i.val+j.val ≤ 6 ∧ k.val+l.val+2 ≤ 2*a ∧ i.val+l.val ≤ a+1 ∧ k.val+j.val ≤ a+1 ∧
    k.val ≤ i.val+a-1 ∧ k.val+i.val ≤ a+4 := by
  obtain ⟨_,⟨p,q,eq,le,ne⟩,high⟩ := SliceHit.extract (t:=i.val-3) src (by
    rintro u ⟨p,q,e,_,ne⟩
    have := support J i j p q ne
    unfold orig at this
    omega)
  have := support J i j p q ne
  unfold orig caps at this
  omega

theorem translate_row (J : Coeff K a 4 2) (ne : J ≠ 0) (φ : K →+* Fr K) :
    ∃ (B : Arr K a) (N : ℕ) (r : Fr K) (F : K → K → K → K → Polynomial K),
    B ≠ 0 ∧ Alt4 B ∧ (∀ i j k l, B i j k l ≠ 0 → Cap a i.val j.val k.val l.val) ∧
    (∀ u s v y, Eight.eval B u s v y = (F u s v y).coeff N) ∧
    (∀ u s v y, φ s = base s + inc Polynomial.X → φ y = base y + inc Polynomial.X →
       φ u = base u → φ v = base v → inc (F u s v y) = r * φ (EvenStage.eval J u s v y)) := by
  have nz : expand J ≠ 0 := by
    intro h
    apply ne
    funext t
    rw [← extractAtom J t,h]
    rfl
  obtain ⟨A,N,r,F,nz,alt,src,he,hf⟩ := translate (OrderOne.Shift.switch (expand J))
    (switch_ne nz) (switched _ (expanded_alt J)) φ
  refine ⟨OrderOne.Shift.switch A,N,r,fun u s v y => F s y u v,switch_ne nz,switched _ alt,?_,?_,?_⟩
  · intro i j k l e
    change A k l i j ≠ 0 at e
    have f := shift_bound (J:=J) (src k l i j e)
    rw [alt.1] at e
    have g := shift_bound (J:=J) (src l k j i e)
    unfold Cap
    omega
  · intro u s v y
    rw [Eight.eval,switch_val,he]
  · intro u s v y hs hy hu hv
    rw [hf _ _ _ _ hs hy hu hv,switch_val,evaluated]

#print axioms translate_row
end
end Harborth.EvenStage.Eight.Original
