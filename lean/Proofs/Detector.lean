import ConjdE2Eq2_Thm124_125
import ConjdOddE2Eq1

/- Conjecture D, small-side theorem. Reuse the 5-point and 7-point auxiliary
   results of the degree-two argument for the omitted odd degree-one cases. -/
open scoped BigOperators Matrix
namespace Harborth.Paper2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma split_one {R : Type} [Fintype R] [DecidableEq R]
    (E : Fin 1 → R → ZMod 2) (h : ∀ b, 2 ≤ (Finset.univ.filter fun x => E 0 x = b).card) :
    SplitsB E (E 0) := by
  have pick (b : ZMod 2) : ∃ p ∈ B_set E, E 0 p = b := by
    obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (h b)
    have ep := (Finset.mem_filter.mp hp).2
    have eq := (Finset.mem_filter.mp hq).2
    refine ⟨p, (mem_B_set_iff E p).mpr ?_, ep⟩
    rintro ⟨c,α,hc⟩
    have u := hc p
    have v := hc q
    simp [ep] at u
    simp [eq, ne.symm] at v
    exact one_ne_zero (u.trans v.symm)
  exact ⟨pick 1, pick 0⟩

theorem conjd_n7_31 (L : Tournament (Fin 7)) :
    (biformMat L (genNodes 7 (ZMod 2)) 3 1).det ≠ 0 ∧
    (biformMat L (genNodes 7 ℚ) 3 1).det ≠ 0 := by
  obtain ⟨a, r, har, h23⟩ := exists_pair_23_n7 L
  let U := {x : Fin 7 // x ≠ a}
  let r' : U := ⟨r,har.symm⟩
  let R := {x : U // x ≠ r'}
  let ind : Fin 1 → U → ZMod 2 :=
    fun _ q => if q = r' then 0 else L.adj q.1 a + L.adj q.1 r
  let E : Fin 1 → R → ZMod 2 := fun i q => ind i q.1
  have h5 : Fintype.card R = 5 := by
    unfold R U
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have card : (Finset.univ.filter fun x : R => E 0 x = 1).card =
      (Finset.univ.filter fun x : Fin 7 => x ≠ a ∧ x ≠ r ∧ L.adj x a ≠ L.adj x r).card := by
    have aux : ∀ x y : ZMod 2, x + y = 1 ↔ x ≠ y := by decide
    apply Finset.card_bij (fun q _ => q.1.1)
    · intro q hq
      have hr : q.1.1 ≠ r := fun e => q.2 (Subtype.ext e)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.1.2,hr,
        (aux _ _).mp (by simpa [E,ind,q.2] using (Finset.mem_filter.mp hq).2)⟩
    · intro x _ y _ h
      exact Subtype.ext (Subtype.ext h)
    · intro y hy
      obtain ⟨_,ya,yr,diff⟩ := Finset.mem_filter.mp hy
      let q : R := ⟨⟨y,ya⟩,fun e => yr (congrArg Subtype.val e)⟩
      exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simp only [E,ind,if_neg q.2]; exact (aux _ _).mpr diff⟩,rfl⟩
  have split : SplitsB E (E 0) := by
    apply split_one
    intro b
    have both := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : R => E 0 x = 1)
    rw [Finset.card_univ, h5] at both
    have flip : ∀ x : ZMod 2, x ≠ 1 ↔ x = 0 := by decide
    simp_rw [flip] at both
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) b with rfl|rfl <;> omega
  obtain ⟨K,_,_,w,hw,det⟩ := det_Kmat_base E split
  obtain ⟨w',hw',det'⟩ := odd_final_wr_infty (inducedTournament L (fun q => q ≠ a))
    r' 0 ind (by simp [ind]) w hw det
  obtain ⟨z,hz,hz'⟩ := oddBordered_step1_coalesce (by decide) L har (d := 2) (by decide)
    w' hw' det'
  exact biform_nondeg_of_oddBordered_det_ne_zero (by decide : 1 ≤ 3) rfl L
    (oddBordered_gen_of_char2_witness (d := 2) L
      ⟨RatFunc (RatFunc K),inferInstance,inferInstance,z,hz,hz'⟩)

#print axioms conjd_n7_31

/-- Equality of generic entries persists at every distinct-node specialization.
Only the cleared polynomials are specialized. -/
private lemma specialize_entry {N e d : ℕ} {K : Type} [Field K] [CharP K 2]
    (L : Tournament (Fin N)) {w : Fin N → K} (hw : Function.Injective w)
    (i j k : Fin (e+1) × Fin (d+1))
    (eq : biformMat L (genNodes N (ZMod 2)) e d i j =
          biformMat L (genNodes N (ZMod 2)) e d i k) :
    biformMat L w e d i j = biformMat L w e d i k := by
  let P := biformPolyMat (ZMod 2) L e d
  have hp : P i j = P i k := by
    apply IsFractionRing.injective (MvPolynomial (Fin N) (ZMod 2)) (GenField N (ZMod 2))
    have eval := biformPolyMat_eval₂ (genBaseHom N (ZMod 2)) L (genNodes_injective N (ZMod 2)) e d
    rw [eval₂_genNodes_eq_algebraMap] at eval
    let φ := algebraMap (MvPolynomial (Fin N) (ZMod 2)) (GenField N (ZMod 2))
    change (P.map φ) i j = (P.map φ) i k
    unfold φ
    unfold P
    rw [eval, Matrix.smul_apply, Matrix.smul_apply, eq]
  let φ := ZMod.castHom (show 2 ∣ 2 by decide) K
  have eval := biformPolyMat_eval₂ φ L hw e d
  apply mul_left_cancel₀ (pow_ne_zero 2 (eval₂_deltaAllPoly_ne_zero φ hw))
  let D := MvPolynomial.eval₂ φ w (deltaAllPoly N (ZMod 2)) ^ 2
  change (D • biformMat L w e d) i j = (D • biformMat L w e d) i k
  unfold D
  rw [← eval, Matrix.map_apply, Matrix.map_apply]
  exact congrArg _ hp

private lemma distinct_entries_n5 (L : Tournament (Fin 5)) :
    biformMat L (genNodes 5 (ZMod 2)) 1 1 (1,0) (1,0) ≠
    biformMat L (genNodes 5 (ZMod 2)) 1 1 (1,0) (0,1) := by
  obtain ⟨K,_,_,w,hw,hT⟩ := det_T2_ne_zero_n5 (Fintype.card_fin 5) L
  intro eq
  have h := specialize_entry L hw _ _ _ eq
  let T := Matrix.of fun b d : Fin 2 =>
    ∑ p : Fin 5, ∑ q : Fin 5, tourEntry (K := K) (L.adj p q) * lagWt w p * lagWt w q *
      (w p + w q) ^ 2 * w p ^ d.1 * w q ^ b.1
  have h00 : T 0 0 = 0 := by
    simpa [T,psiVec] using psiVec_zero_eq_zero (by decide) L hw 0
  have h01 : T 0 1 = 0 := by
    rw [← sub_self (biformMat L w 1 1 (1,0) (0,1)), ← h] -- replace zero
    conv_rhs => rhs; rw [h]
    simp only [T,Matrix.of_apply,biformMat,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
      lagWt_eq_lagrangeWeight,mul_one,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← char2_sub_eq_add]
    simp only [Nat.add_zero,Nat.zero_add,pow_zero,pow_one,mul_one]
    rw [← char2_neg_eq ((w p - w q) ^ 2)]
    ring
  change T.det ≠ 0 at hT
  exact hT (by rw [Matrix.det_fin_two,h00,h01]; ring)

set_option maxHeartbeats 900000 in
theorem conjd_n5_11 (L : Tournament (Fin 5)) :
    (biformMat L (genNodes 5 (ZMod 2)) 1 1).det ≠ 0 ∧
    (biformMat L (genNodes 5 ℚ) 1 1).det ≠ 0 := by
  suffices good : (biformMat L (genNodes 5 (ZMod 2)) 1 1).det ≠ 0 from
    ⟨good,biform_rat_of_char2_det_ne_zero L good⟩
  intro bad
  obtain ⟨f,hf,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have diag := biform_diag_zero_of_ker (by decide : 1+1+3=5) L f ker
  obtain ⟨g,factor,zero⟩ := (bivar_factor_diag (by decide) (genNodes_injective 5 (ZMod 2)) f diag).2
    (by decide) (by decide)
  let K := GenField 5 (ZMod 2)
  let _ : CharP K 2 := charP_genField_zmod2 5
  have ng : g (0,0) ≠ 0 := by
    intro h
    apply hf
    apply zero
    funext t
    have : t = (0,0) := Subsingleton.elim _ _
    rw [this,h]; rfl
  have h00 := factor 0 0
  have h01 := factor 0 1
  have h10 := factor 1 0
  have h11 := factor 1 1
  simp [evalBivar,Fintype.sum_prod_type,Fin.sum_univ_two] at h00 h01 h10 h11
  simp [h00,char2_neg_eq] at h01 h10
  simp [h00,h01,h10,← add_assoc,char2_add_self] at h11
  have row := congrFun ker (1,0)
  simp only [Nat.reduceAdd,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,h00,h01,h10,h11,
    Pi.zero_apply,mul_zero,zero_add,add_zero,← add_mul] at row
  have z := (mul_eq_zero.mp row).resolve_right ng
  apply distinct_entries_n5 L
  rw [← sub_eq_zero,char2_sub_eq_add,add_comm]
  exact z

#print axioms conjd_n5_11

/-- The two generic fields in the public statement. -/
def DetectorHolds {N : ℕ} (L : Tournament (Fin N)) (a b : ℕ) : Prop :=
    (biformMat L (genNodes N (ZMod 2)) a b).det ≠ 0 ∧
    (biformMat L (genNodes N ℚ) a b).det ≠ 0

theorem conjd_e2_eq_1_all_N {N a : ℕ} (size : a + 4 = N) (L : Tournament (Fin N)) :
    DetectorHolds L a 1 := by
  subst N
  rcases Nat.even_or_odd a with ⟨t,h⟩ | ⟨t,h⟩
  · obtain rfl : a = 2 * t := by omega
    cases t with
    | zero =>
      have p := conjd_e2_eq_0 (by decide : 3 ≤ 4) (reverseTournament L)
      exact ⟨(biformMat_det_ne_zero_iff_reverse L _ 0 1).mpr p.1,
             (biformMat_det_ne_zero_iff_reverse L _ 0 1).mpr p.2⟩
    | succ t => exact conjd_e2_eq_1_even (Nat.succ_pos t) L
  · obtain rfl : a = 2*t+1 := by omega
    rcases show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega with rfl | rfl | h'
    · exact conjd_n5_11 L
    · exact conjd_n7_31 L
    · exact conjd_e2_eq_1_odd h' L

private theorem conjd_second_small {N a b : ℕ} (size : a+b+3 = N) (small : b ≤ 2)
    (L : Tournament (Fin N)) : DetectorHolds L a b := by
  rcases show b = 0 ∨ b = 1 ∨ b = 2 by omega with rfl | rfl | rfl
  · rw [show a = N - 3 by omega]
    exact conjd_e2_eq_0 (by omega) L
  · exact conjd_e2_eq_1_all_N (by omega) L
  · rw [show a = N - 5 by omega]
    exact conjd_e2_eq_2_all_N (by omega) L

/-- The small-side branch of Theorem 1.1, including both orientations and
the endpoints N=3,4. Does not use the separate balanced-box theorem of SS. -/
theorem conjd_small_side {N a b : ℕ} (size : a+b+3 = N) (small : min a b ≤ 2)
    (L : Tournament (Fin N)) : DetectorHolds L a b := by
  by_cases h : b ≤ 2
  · exact conjd_second_small size h L
  have p := conjd_second_small (show b+a+3 = N by omega) (by omega) (reverseTournament L)
  exact ⟨(biformMat_det_ne_zero_iff_reverse L _ a b).mpr p.1,
         (biformMat_det_ne_zero_iff_reverse L _ a b).mpr p.2⟩

#print axioms conjd_small_side
end Harborth.Paper2
