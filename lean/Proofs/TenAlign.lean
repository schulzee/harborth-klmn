import TenPen
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]
open Polynomial
set_option maxHeartbeats 1600000

variable {φ : K →+* Fr K} {c : Fr K} {A P : Arr K} {B Q : Box K[X] 5 4}
  (cap : Column A) (pen : Pen A P)
  (eqA : Scaled φ c (switch A) B) (eqP : Scaled φ c (switch P) Q)
  {b M : ℕ} (bd : ∀ i j k l, (action B i j k l).natDegree ≤ b)
  (gp : ∀ i j l, (action Q i j 6 l).natDegree ≤ M)

include cap eqA in
lemma shift_D (j : I 6) (i l : I 5) (nz : B i l 5 j ≠ 0) :
    1 ≤ i.val ∧ i.val ≤ 4 ∧ (i.val = 4 → l.val = 0) := by
  have h := cap 5 j i l (eqA.src nz)
  unfold CapCol at h
  change _ ∧ 5 ≤ _ ∧ 5 + _ + _ ≤ _ ∧ _ at h
  omega

include pen eqP in
lemma shift_G (j : I 6) (i l : I 5) (nz : Q i l 6 j ≠ 0) :
    2 ≤ i.val ∧ i.val ≤ 4 ∧ l.val = 0 := pen.band _ _ _ (eqP.src nz)

include pen eqA eqP in
lemma common_edge (j : I 6) :
    slice B 0 5 j 4 = slice Q 0 6 j 4 := by
  unfold slice
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : B 4 l 5 j = Q 4 l 6 j := by
    apply inc_inj
    rw [eqA 4 l 5 j,eqP 4 l 6 j]
    simp only [switch,pen.edge]
  rw [hc]

include pen eqP gp in
lemma narrow {i j k l} (nz : switch (extract (action Q) M) i j k l ≠ 0)
    (hi : i.val = 6) : k.val ≤ 2 := by
  have h : i = (6 : I 6) := Fin.ext hi
  subst i
  have src (p : I 5) (ne : slice Q l 6 j p ≠ 0) : 2 ≤ p.val ∧ p.val ≤ 4 := by
    obtain ⟨q,_,e⟩ := slice_src ne
    have u := shift_G pen eqP j p q e
    exact ⟨u.1,u.2.1⟩
  obtain ⟨p,ne,le⟩ := leading_source (slice Q l 6 j) Fin.val (t:=2) (i:=k.val)
    (fun p hp => (src p hp).1) (slice_degree l 6 j (fun p => gp p l j))
    (by rw [shifted]; exact nz)
  have := (src p ne).2
  omega

include cap pen eqA eqP bd gp in
lemma aligned (j : I 6) (hm : b+1 ≤ M) :
    extract (action Q) M 2 0 6 j =
      if M = b+1 then extract (action B) b 3 0 5 j else 0 := by
  have u (p q : I 5) (_ : (0:I 5).val ≤ q.val) (nz : B p q 5 j ≠ 0) :
      1 ≤ p.val ∧ p.val ≤ (4:I 5).val :=
    ⟨(shift_D cap eqA j p q nz).1,(shift_D cap eqA j p q nz).2.1⟩
  have v (p q : I 5) (_ : (0:I 5).val ≤ q.val) (nz : Q p q 6 j ≠ 0) :
      2 ≤ p.val ∧ p.val ≤ (4:I 5).val :=
    ⟨(shift_G pen eqP j p q nz).1,(shift_G pen eqP j p q nz).2.1⟩
  have d := fun p => bd p 0 5 j
  rw [edge_action 2 4 0 6 j 2 rfl v (fun p => gp p 0 j),← common_edge pen eqA eqP,
    edge_action 3 4 0 5 j 1 rfl u d]
  split
  next e => rw [e,pow_succ,mul_right_comm,coeff_mul_X]
  next e =>
    rw [coeff_X_pow_mul',if_pos (by omega)]
    exact edge_bound 3 4 0 5 j 1 rfl u d _ (by omega)

#print axioms aligned

end
end Harborth.EvenStage.Ten

