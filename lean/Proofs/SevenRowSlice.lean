import SpokeExtractDivide

/-! K567 §5, row descent. The quotient remains in a fixed coefficient box.
Zero padding leaves evaluation unchanged. -/
namespace Harborth.BasePaper.Spoke.Seven
open Extract Finset
noncomputable section
variable {K : Type} [Field K] {n d : ℕ}

def padSlice (A : Slice K n) : Slice K (n+1) :=
  fun i j => if hi : i.val < n then if hj : j.val < n then A ⟨_,hi⟩ ⟨_,hj⟩ else 0 else 0

lemma pad_eval (A : Slice K n) (s t : K) : at2 (padSlice A) s t = at2 A s t := by
  simp [at2,Fin.sum_univ_castSucc,padSlice]

lemma pad_hit {A : Slice K n} {i j : Fin (n+1)} (ne : padSlice A i j ≠ 0) :
    ∃ r t : Fin n, r.val = i.val ∧ t.val = j.val ∧ A r t ≠ 0 := by
  unfold padSlice at ne
  split at ne
  · next hi =>
    split at ne
    · next hj => exact ⟨⟨_,hi⟩,⟨_,hj⟩,rfl,rfl,ne⟩
    · contradiction
  · contradiction

lemma row_slice [Infinite K] [CharP K 2] {A : Box K d 5}
    (zero : ∀ x s y, val A x s y s = 0) :
    ∃ B : Box K d 5, (∀ x s y t, val A x s y t = (s+t)*val B x s y t) ∧
      ∀ f g e h, B f g e h ≠ 0 →
        (∃ r t, e.val+1 ≤ r.val ∧ r.val+t.val=e.val+h.val+1 ∧ A f g r t ≠ 0) ∧
        (∃ r t, h.val+1 ≤ t.val ∧ r.val+t.val=e.val+h.val+1 ∧ A f g r t ≠ 0) := by
  let x (m : ℕ) (i : Fin m) := Infinite.natEmbedding K i.val
  have hx (m : ℕ) : Function.Injective (x m) :=
    (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have div (f g : Fin d) : ∃ B : Slice K 5, Step (padSlice (A f g)) B := by
    apply divide _ (hx 11) (by decide)
    · intros; omega
    intro i
    rw [pad_eval]
    refine both (hx d) le_rfl (A:=fun f g => at2 (A f g) (x 11 i) (x 11 i)) ?_ f g
    intro p q
    rw [← rows]; exact zero _ _ _
  choose B hB using div
  refine ⟨B,?_,?_⟩
  · intro u s v t
    rw [rows,rows,at2,at2]
    simp only [mul_sum]
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    rw [← pad_eval (A f g),(hB f g).eval]
    ring
  intro f g e h ne
  obtain ⟨⟨i,j,hi,hij,z⟩,⟨k,l,hl,hkl,w⟩⟩ := (hB f g).reach ne
  obtain ⟨p,q,hp,hq,nz⟩ := pad_hit z
  obtain ⟨r,t,hr,ht,nw⟩ := pad_hit w
  exact ⟨⟨p,q,by omega,by omega,nz⟩,⟨r,t,by omega,by omega,nw⟩⟩

lemma row_symm [Infinite K] [CharP K 2] {A B : Box K d 5} (sy : Symm A)
    (eq : ∀ u s v y, val A u s v y = (s+y)*val B u s v y) : Symm B := by
  have h : B - flipBox B = 0 := by
    apply val_off
    intro u s v y _ ne
    have t : val B u s v y = val (flipBox B) u s v y := by
      rw [flip_eval]
      apply mul_left_cancel₀ (add_ne ne)
      rw [← eq,add_comm s y,← eq,← flip_eval A]
      rw [show flipBox A = A from funext fun f => funext fun g =>
        funext fun e => funext fun h => (sy f g e h).symm]
    simpa only [Extract.val, Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr t
  have z := sub_eq_zero.mp h
  exact fun f g e h => congrFun (congrFun (congrFun (congrFun z f) g) e) h

end
end Harborth.BasePaper.Spoke.Seven
