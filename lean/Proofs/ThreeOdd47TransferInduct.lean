import ThreeOdd47TransferStrip

/-! R96 §9.4. Derive the full positive-total tests from the first division and
the weighted-square test with deficit one removed. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index First
variable {G : B1 a b 1} {S : System a b}

/-- The part of 9.2 which remains after 9.3 cancels deficit one. -/
def high (a b i u v : ℕ) (q : Index) : Prop :=
  q.ok a b ∧ 2 ≤ q.D a ∧ 2*i ≤ q.D a + 2*u + 1 ∧ 2*v ≤ q.n ∧
  (v+1 = i → q.i ≤ q.n ∨ (q.i = q.n+1 ∧ 2*i ≤ q.i+1))

def Square (G : B1 a b 1) (S : System a b) : Prop :=
  ∀ i u v : ℕ, 2 ≤ i → u < i → 0 < v → v < i →
    (∀ q, high a b i u v q → phi G S q = 0) →
    ∀ g < a, ∀ y ≤ b, ∀ t ≤ b,
    M G (delta a g y t * (mono u v 0 0 * S.r i)) = 0

theorem peel_row {p : Index} {N g y t u v : ℕ} (H : Lift G S ∨ Central G S)
    (hp : p.ok a b) (hs : p.s+1 = a)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0)
    (hu : u ≤ p.i) (hg : g < a) (hx : g+u = p.x) (hy : y+v < b+p.i)
    (ht : t ≤ b) (hn : y+v+t = p.n)
    (z : M G (delta a g y t * (mono u v 0 0 * S.r p.i)) = 0) :
    phi G S p = 0 := by
  have hp' := hp
  unfold ok box at hp'
  unfold n at hn
  have k := delta_peel (G:=G) (S:=S) (i:=p.i) (e:=p.s) (g:=g) (y:=y) (t:=t)
    (u:=u) (v:=v) (by omega) (by
      intro x s sum sm ux gs
      apply ih
      · simp only [ok,box]; omega
      · refine prior_row rfl ?_ ?_ sm
        · exact hn
        · simp only [D]; omega)
    (by rw [hs]; exact z)
  rw [hx] at k
  exact (relocate H (i:=p.i) (x:=p.x) (s:=p.s) (y:=p.y) (t:=p.t) hp hy ht hn.symm).trans k

theorem case_diag {p : Index} {N : ℕ} (H : Lift G S ∨ Central G S)
    (h : DoneX G S) (hp : p.ok a b) (hs : p.s+1 = a)
    (small : p.i < a+b+1) (hx : p.x < a) (hn : p.i ≤ p.n)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0) :
    phi G S p = 0 := by
  let y := min (b-1) (p.n-p.i)
  let t := p.n-p.i-y
  have hp' := hp
  unfold ok box at hp'
  unfold n at hn
  have hy : y < b := by unfold y n; omega
  have ht : t ≤ b := by unfold t y n; omega
  have hz : y+p.i+t = p.n := by unfold t y n; omega
  apply peel_row H hp hs ih (Nat.zero_le _) hx (Nat.add_zero _) (by omega) ht hz
  apply shift_diag h small hx.le hy.le ht
  intro l hi _
  apply delta_kill hx.le
  intro x s sum sm ux gs
  apply ih
  · simp only [ok,box]; unfold n at hz; omega
  · apply prior_diag (by exact hn) hi.le
    · simp only [n]; unfold n at hz; omega
    · simp only [D]; omega
    · simp only; omega

theorem prior_high {a b N : ℕ} {p q : Index} (hp : p.ok a b)
    (hs : p.s+1 = a) (large : ¬ (p.x < a ∧ p.i ≤ p.n))
    (hN : p.i < N) (hq : high a b p.i (p.x-(a-1)) (min (p.i-1) p.n) q) :
    Prior a N p q := by
  obtain ⟨_,d,m,y,u⟩ := hq
  unfold ok box at hp
  have pn : 1 ≤ p.n := hp.2.2.2.2.2.2
  have dp : p.D a = a+p.i-1-p.x := by unfold D; omega
  by_cases i : p.i ≤ p.n+1
  · specialize u (by omega)
    have j : q.i ≤ q.n+1 := by omega
    unfold Prior Index.stage Index.rank
    simp only [if_pos i,if_pos j]
    right
    refine ⟨trivial,Or.inl ?_⟩
    unfold weight
    split_ifs <;> omega
  · left
    unfold Index.stage
    rw [if_neg i]
    split <;> omega

theorem case_square {p : Index} {N : ℕ} (H : Lift G S ∨ Central G S)
    (sq : Square G S) (hp : p.ok a b) (hs : p.s+1 = a)
    (large : ¬ (p.x < a ∧ p.i ≤ p.n)) (hN : p.i < N)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0) :
    phi G S p = 0 := by
  let u := p.x-(a-1)
  let v := min (p.i-1) p.n
  let g := min p.x (a-1)
  let y := min b (p.n-v)
  let t := p.n-v-y
  have hp' := hp
  unfold ok box at hp'
  have pn : 1 ≤ p.n ∧ p.n+2 ≤ 2*b+p.i := by unfold n; omega
  have hi : 2 ≤ p.i := by omega
  have hu : u < p.i := by unfold u; omega
  have hv : 0 < v ∧ v < p.i := by unfold v; omega
  have hg : g < a := by unfold g; omega
  have hy : y ≤ b := min_le_left _ _
  have ht : t ≤ b := by unfold t y v; omega
  have e : y+v+t = p.n := by unfold t y v; omega
  apply peel_row H hp hs ih hu.le hg (by unfold g u; omega) (by omega) ht e
  exact sq _ _ _ hi hu hv.1 hv.2 (fun q hq =>
    ih q hq.1 (prior_high hp hs large hN hq)) g hg y hy t ht

theorem positive (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (h : DoneX G S) (sq : Square G S) : PositiveX G S := by
  intro i x y s t hm
  by_contra nz
  let V := fun p : Index => p.ok a b ∧ phi G S p ≠ 0
  have small : ∀ p, V p → p.i < a+b+1 ∧ p.s < a := by
    intro p hp
    refine ⟨?_,hp.1.2.1⟩
    by_contra! big
    have z : S.r p.i = 0 := by
      by_contra ne
      obtain ⟨m,hm⟩ := support_nonempty.mpr ne
      have h := span_iff.mp (r_mem H p.i) m hm
      unfold shape at h; omega
    exact hp.2 (by simp [phi,z])
  obtain ⟨p,⟨hp,np⟩,top⟩ := Index.top (V:=V) ⟨⟨i,x,y,s,t⟩,hm,nz⟩ a (a+b+1) small
  obtain ⟨lt,ps⟩ := small p ⟨hp,np⟩
  have ih : ∀ q, q.ok a b → Prior a (a+b+1) p q → phi G S q = 0 :=
    fun q k r => by_contra fun nq => top q r ⟨k,nq⟩
  apply np
  by_cases hs : p.s+1 < a
  · obtain ⟨q,hq,hi,hn,hd,e⟩ := next_test hb H hp hs
    exact e.trans (ih q hq (prior_shift lt hi hn hd))
  by_cases diag : p.x < a ∧ p.i ≤ p.n
  · exact case_diag H h hp (by omega) lt diag.1 diag.2 ih
  exact case_square H sq hp (by omega) diag lt ih

#print axioms positive

end
end Harborth.ThreeOdd47.Slot.Transfer
