import SpokeExtractGrid

/-! K567, §4. Divide first by the row difference and then by the column
difference. Both endpoint witnesses are necessary for the four mixed bounds. -/
namespace Harborth.BasePaper.Spoke.Extract
noncomputable section
variable {K : Type} [Field K] {a d L n : ℕ}

lemma Step.reach {A : Slice K (n+1)} {B : Slice K n} (h : Step A B)
    {i j : Fin n} (ne : B i j ≠ 0) :
    (∃ u v, i.val+1 ≤ u.val ∧ u.val+v.val = i.val+j.val+1 ∧ A u v ≠ 0) ∧
    (∃ u v, j.val+1 ≤ v.val ∧ u.val+v.val = i.val+j.val+1 ∧ A u v ≠ 0) :=
  witnesses h (by rw [poly_coeff]; exact ne)

lemma support_of_steps {A : Box K (d+L+1) (a+L+1)} {B : Box K (d+L+1) (a+L)}
    {C : Box K (a+L) (d+L)} (cap : Caps a d L A)
    (r : ∀ f g, Step (A f g) (B f g)) (c : ∀ e h, Step (swap B e h) (C e h)) :
    Support a d L (swap C) := by
  intro f g e h ne
  obtain ⟨⟨p,q,hp,hpq,n₁⟩,⟨i,j,hj,hij,n₂⟩⟩ := (c e h).reach (i:=f) (j:=g) ne
  obtain ⟨⟨u,v,hu,huv,t₁⟩,⟨w,x,hx,hwx,t₂⟩⟩ := (r p q).reach (i:=e) (j:=h) n₁
  obtain ⟨⟨k,l,hk,hkl,t₃⟩,⟨m,o,ho,hmo,t₄⟩⟩ := (r i j).reach (i:=e) (j:=h) n₂
  have a₁ := cap _ _ _ _ t₁
  have a₂ := cap _ _ _ _ t₂
  have a₃ := cap _ _ _ _ t₃
  have a₄ := cap _ _ _ _ t₄
  unfold EvenStage.orig EvenStage.caps
  omega

lemma add_ne [CharP K 2] {x y : K} (ne : x ≠ y) : x+y ≠ 0 := by
  rw [← CharTwo.sub_eq_add]
  exact sub_ne_zero.mpr ne

lemma symm_of_eval [CharP K 2] [Infinite K] {A : Box K (d+1) (a+1)}
    {J : Box K d a} (sy : Symm A)
    (eq : ∀ u s v y, val A u s v y = (u+v)*(s+y)*val J u s v y) : Symm J := by
  have h : J - flipBox J = 0 := by
    apply val_off
    intro u s v y uv sy'
    have t : val J u s v y = val (flipBox J) u s v y := by
      rw [flip_eval]
      apply mul_left_cancel₀ (mul_ne_zero (add_ne uv) (add_ne sy'))
      rw [← eq,add_comm u v,add_comm s y,← eq,← flip_eval A]
      rw [show flipBox A = A from funext fun f => funext fun g =>
        funext fun e => funext fun h => (sy f g e h).symm]
    simpa only [val, Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr t
  have z := sub_eq_zero.mp h
  exact fun f g e h => congrFun (congrFun (congrFun (congrFun z f) g) e) h

theorem extract [Infinite K] [CharP K 2] (A : Box K (d+L+1) (a+L+1)) (ha : L < a)
    (hd : L < d) (ne : A ≠ 0) (sy : Symm A) (cap : Caps a d L A)
    {s : Fin (2*a+1) → K} {u : Fin (2*d) → K} (hs : Function.Injective s)
    (hu : Function.Injective u) (row : ∀ p i j, val A (u i) (s p) (u j) (s p) = 0)
    (col : ∀ i p q, val A (u i) (s p) (u i) (s q) = 0) :
    ∃ J : Box K (d+L) (a+L), J ≠ 0 ∧ Symm J ∧ Support a d L J ∧
      ∀ u s v y, val A u s v y = (u+v)*(s+y)*val J u s v y := by
  have r (f g : Fin (d+L+1)) : ∃ B : Slice K (a+L), Step (A f g) B := by
    apply divide _ hs (by omega)
    · intro e h z
      have := (cap f g e h z).2.1
      omega
    intro p
    refine both hu (show d+L+1 ≤ 2*d by omega)
      (A:=fun f g => at2 (A f g) (s p) (s p)) ?_ f g
    intro i j
    rw [← rows]; exact row p i j
  choose B hB using r
  have c (e h : Fin (a+L)) : ∃ C : Slice K (d+L), Step (swap B e h) C := by
    apply divide _ hu (by omega)
    · intro f g z
      obtain ⟨p,q,_,_,nz⟩ := ((hB f g).reach (i:=e) (j:=h) z).1
      exact (cap f g p q nz).1
    intro i
    refine off hs (show a+L ≤ 2*a by omega)
      (A:=fun e h => at2 (swap B e h) (u i) (u i)) ?_ e h
    intro p q pq
    rw [← cols]
    have z := col i p q
    rw [row_step hB] at z
    exact (mul_eq_zero.mp z).resolve_left (add_ne (hs.ne pq))
  choose C hC using c
  have eq : ∀ u s v y, val A u s v y = (u+v)*(s+y)*val (swap C) u s v y := by
    intro u s v y
    rw [row_step hB,col_step hC]
    ring
  refine ⟨swap C,?_,symm_of_eval sy eq,support_of_steps cap hB hC,eq⟩
  intro z
  apply ne
  apply val_off
  intro u s v y _ _
  rw [eq,z]
  simp [val]

#print axioms extract
end
end Harborth.BasePaper.Spoke.Extract
