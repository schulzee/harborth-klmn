import Even47KeysEndpoint
import Even47ColumnMoment
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J N : Slot a d}
set_option maxHeartbeats 1400000

def yz (a d : ℕ) : Slot a d := fun i _ q r => s r * (u i + u q)
def sz (a d : ℕ) : Slot a d := fun i p q _ => s p * (u i + u q)

theorem yz_split (D : B1 a d) (hv : J ∈ spanOf (safe a d)) (hw : N ∈ spanOf (safe a d)) :
    R D (yz a d * J * N) = H D (yz a d * J * N) + H D (rev (yz a d * J * N)) := by
  let B := R D - (H D + (H D).comp (flipMap a d))
  have base (e f : Powers) (he : safe a d e) (hf : safe a d f) :
      B (yz a d * mono e * mono f) = 0 := by
    have h : yz a d * mono e * mono f = mono (shiftP e f 0 0) + mono (shiftP e f 1 0) := by
      funext i p q r
      simp only [yz,Pi.mul_apply,Pi.add_apply,mono,shiftP,pow_add,Nat.sub_zero,
        Nat.sub_self,pow_zero,pow_one]
      ring
    have t (i : ℕ) (hi : i ≤ 1) : B (mono (shiftP e f i 0)) = 0 := by
      apply sub_eq_zero.mpr
      apply mon_split
      apply threshold <;> unfold safe at he hf <;> simp only [shiftP] <;> omega
    rw [h,map_add,t 0 (by decide),t 1 (by decide),add_zero]
  apply sub_eq_zero.mp
  change B _ = 0
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨e,he,rfl⟩ := h
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨f,hf,rfl⟩ := h
      exact base e f he hf
    | zero => simp
    | add x y _ _ h g => rw [mul_add,map_add,h,g,add_zero]
    | smul c x _ h => rw [mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h g => rw [mul_add,add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]

def testCol (p : A a) : Slot a d →ₗ[K a d] K a d where
  toFun f := ∑ i, ∑ q, weight (u (a:=a)) i * weight u q * (u q * f i p q p)
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem col_double (p : A a) (h : N ∈ spanOf (fun e => e.u+e.v+3 ≤ 2*d)) (g : J ∈ spanOf (fun e => e.u+e.v+3 ≤ 2*d)) :
    testCol p (N*J) = 0 := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨e,he,rfl⟩ := h
    induction g using Submodule.span_induction with
    | mem y g =>
      obtain ⟨f,hf,rfl⟩ := g
      have hz := double_power (u_injective (a:=a) (d:=d)) (u_injective (a:=a) (d:=d))
        (b:=e.u+f.u) (c:=e.v+f.v+1) (by rw [Fintype.card_fin]; omega)
      rw [← mul_zero (s (d:=d) p ^ e.s * s p ^ e.y * s p ^ f.s * s p ^ f.y),← hz]
      simp only [testCol,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,mono,sum_mul]
      simp only [mul_sum,pow_add,pow_one]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    | zero => simp
    | add x y _ _ h g => rw [mul_add,map_add,h,g,add_zero]
    | smul c x _ h => rw [mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h g => rw [add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [smul_mul_assoc,map_smul,h,smul_zero]

/-- Complement N(vN+uN*) on one row. Its free sum splits into two short
double moments. This avoids a polynomial quotient in the initial square. -/
theorem row_half (D : B1 a d) (p : A a) (h : N ∈ spanOf (fun e => e.u+e.v+3 ≤ 2*d))
    (half : ∀ i q, N i p q p + N q p i p = J i p q p) :
    Compare.row D u p (fun i q => (u i+u q)*J i p q p*N i p q p) =
    Compare.row D u p (fun i q => u i*J i p q p^2) := by
  let F := fun i q => N i p q p * (u q * N i p q p + u i * N q p i p)
  have hz : ∑ i, ∑ q, weight (u (a:=a)) i * weight u q * F i q = 0 := by
    have x := col_double p h h
    have y := col_double p h (rev_span (P:=fun e => e.u+e.v+3 ≤ 2*d) (J:=N) (by
      refine Submodule.span_le.mpr ?_ h
      rintro _ ⟨e,he,rfl⟩
      apply mon_mem; simp only [Powers.flip]; omega))
    change ∑ i, ∑ q, weight u i * weight u q * (u q * (N i p q p * N q p i p)) = 0 at y
    rw [sum_comm] at y
    have e := congrArg₂ (· + ·) x y
    rw [zero_add] at e
    refine Eq.trans ?_ e
    simp only [testCol,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold F; ring
  have z := Compare.complement_zero D u p F hz
  have diag (i) : F i i = 0 := by simp [F,CharTwo.add_self_eq_zero]
  simp only [diag,mul_zero,sum_const_zero] at z
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add]
  refine Eq.trans ?_ z
  simp only [Compare.row,← sum_add_distrib,← half,F]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro q _
  rw [CharTwo.add_sq]
  ring_nf
  simp only [show (2 : K a d) = 0 by rw [← one_add_one_eq_two,CharTwo.add_self_eq_zero],mul_zero,add_zero]

theorem first_row (D : B1 a d) (p : A a) (h : N ∈ spanOf (safe a d))
    (half : N + rev N = J) :
    Compare.row D u p (fun i q => (u i+u q)*J i p q p*N i p q p) =
    Compare.row D u p (fun i q => u i*J i p q p^2) := by
  apply row_half D p _ (fun i q => by rw [← half]; rfl)
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨e,he,rfl⟩
  exact mon_mem e he.1

abbrev Sequence (a d : ℕ) := ℕ → Compare.Rows (K a d) a d

theorem zero_square (hJ : J ∈ spanOf (safe a d)) (hN : N ∈ spanOf (safe a d))
    (half : N + rev N = J) (hk : H D (wz a d * J * N) = 0) (hv : Vanish D J)
    (B : Sequence a d) (hB : ∀ p i q, B 0 p i q = J i p q p) :
    Compare.square D s u B 0 = H D (sz a d * J * J) := by
  have sym : rev J = J := by rw [← half]; exact add_comm _ _
  have e : rev N = J + N := by
    rw [← half,add_right_comm]; funext i p q r
    simp only [Pi.add_apply,CharTwo.add_self_eq_zero,zero_add]
  have hs : yz a d * J * N + rev (yz a d * J * N) = wz a d * J * N + sz a d * J * J := by
    rw [show rev (yz a d * J * N) = rev (yz a d) * rev J * rev N from rfl,sym,e]
    funext i p q r
    simp only [Pi.mul_apply,Pi.add_apply,wz,yz,sz,rev]
    ring
  have eq := yz_split D hJ hN
  rw [← map_add,hs,map_add,hk,zero_add] at eq
  rw [← eq]
  change _ = slotSum D _
  unfold Compare.square slotSum
  apply sum_congr rfl; intro p _
  simp_rw [hB]
  rw [← first_row D p hN half]
  simp only [Compare.row,mul_sum]
  apply sum_congr rfl; intro i _
  symm
  rw [sum_eq_single p]
  · rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [Pi.mul_apply,yz,CharTwo.add_self_eq_zero,mul_zero,zero_mul,add_zero]
    exact sum_congr rfl fun _ _ => by ring
  · intro r _ hr
    apply sum_eq_zero
    intro q _
    by_cases hq : i = q
    · subst q; simp [yz,CharTwo.add_self_eq_zero]
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (D.R (.inl (p,i)) (.inl (r,q))) with z|z
    · simp [entry,z]
    · simp [hv i p q r hr.symm hq z]
  · simp

#print axioms zero_square
end
end Harborth.Even47.Ordered
