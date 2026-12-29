import SixColumnPath

namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] {n a : ℕ} {W : Nodes K n} {H V P C J : Grid n K}

def Remainder (C H : Grid n K) := ∃ R X Y, RowPair R ∧ Vert X ∧ Vert Y ∧
  C = H + flip H + R + X + flip Y

lemma path_split (reg : Regular W) (rem : Remainder C H)
    (s : Sym J) (h : Cols W J 6) (r : Rows W J a)
    (p q k l : ℕ) (hp : p ≤ 3) (hq : q ≤ 2) (hk : k < a) (hl : l < a) :
    test W C J p q k l = test W H J p q k l + test W H J q p l k := by
  obtain ⟨R,X,Y,hr,hx,hy,e⟩ := rem
  have f : flip J = J := by funext r t i j; exact s t r j i
  rw [e,test_add,test_add,test_add,test_add,test_flip,test_flip,f,
    pair_zero reg hr h p q k l (by omega),vertical_zero reg hx r p q k l hk,
    vertical_zero reg hy r q p l k hl,add_zero,add_zero,add_zero]

variable [CharP K 2]

lemma collapse (W : Nodes K n) (c : Cross C J) (p q k l : ℕ) :
    test W C (shift W J) p q k l =
      moment W.u (wt W.u) (detect W C (shift W J) k l) (p+q) := by
  let F := fun r t i j => wt W.s r * wt W.s t * (wt W.u i * wt W.u j) *
    C r t i j * (shift W J r t i j * W.u i ^ p * W.u j ^ q * W.s r ^ k * W.s t ^ l)
  have e (r t i) : ∑ j, F r t i j = F r t i i := by
    apply Finset.sum_eq_single i
    · intro j _ ne
      by_cases h : r=t
      · subst r; simp [F,shift,CharTwo.add_self_eq_zero]
      by_cases b : C r t i j = 0
      · simp [F,b]
      simp [F,shift,c _ _ _ _ (Ne.symm ne) h b]
    · simp
  change (∑ r, ∑ t, ∑ i, ∑ j, F r t i j) = _
  simp only [e]
  rw [Finset.sum_comm_cycle]
  simp only [moment,detect,response,MM,M,Finset.sum_mul,Finset.mul_sum,pow_add,F,slice]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma laws (hn : n = 2*a+1) (reg : Regular W) (ind : independent W)
    (tour : ∀ i, Tour (slice C i i)) (hh : Hor H) (rem : Remainder C H) :
    Laws a W C (test W H) (detect W C) where
  cyclic := fun _ _ h => horizontal_zero reg hh h
  linear := test_linear W H
  detector := by
    intro J r s alt z t v i
    have hb : Box W.s (slice J i i) (a+1) := by
      have b (t : Fin n) : Bound W.s (fun x => J x t i i) (a+1) := by
        intro p hp
        rw [← reg.2]
        exact r t i i p (by omega)
      exact ⟨fun t => by rw [show slice J i i t = fun x => J x t i i by
                              funext x; exact s t x i i]; exact b t,b⟩
    have hi : Independent W.s := by
      intro v; obtain ⟨D,h,_⟩ := ind v 0; exact ⟨D,h⟩
    have e := interior_square W.hs hi (tour i) (by omega) hb
      ⟨fun t v => s t v i i,fun t => alt t i⟩ (fun p q hp hq => z p q hp hq i)
    exact congrFun (congrFun e t) v
  split := by
    intro J h r s c p q k l hp hq hk hl
    have sym : Sym (shift W J) := by
      intro t v i j; simp only [shift,s t v i j,add_comm (W.s t)]
    have cols : Cols W (shift W J) 6 := by
      intro t v p q hp
      convert congrArg (fun x => (W.s t + W.s v) * x) (h t v p q hp) using 1
      · simp only [MM,M,shift,Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · simp
    rw [reg.1,← collapse W c,path_split reg rem sym cols r.shift' p q k l hp hq hk hl,
      test_shift,test_shift]
end
end Harborth.SixColumn
