import ThreeOdd47TransferDirect
import ThreeOdd47TransferCap

/-! R96 §§9.2–9.3. The boundary with s=a is the only source
of the extra term. Its contribution is symmetric in the two grades. -/
namespace Harborth.ThreeOdd47.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}
variable {i u w j k : ℕ} {f : Poly a b}

def cut : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if s=a then mono x y (s-1) t else 0

def boundary : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if s=a then mono x y s t else 0

theorem cut_coe (ha : 2 ≤ a) (f : Poly a b) : boundary f = X 2 * cut f := by
  induction f using by_mono with
  | h x y s t =>
    rw [boundary,cut,onMono_apply,onMono_apply]
    split
    next e =>
      have h : (X 2 : Poly a b)^s = X 2 * X 2 ^ (s-1) := by
        rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      unfold mono
      rw [h]; ring
    rw [mul_zero]
  | z => simp
  | add f g h k => rw [map_add,map_add,h,k,mul_add]
  | scale c f h => rw [map_smul,map_smul,h,mul_smul_comm]

theorem cut_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    cut (e S j) ∈ span a b (fun _ _ s t => s<a ∧ t<b) := by
  unfold e
  rw [map_add]
  apply Submodule.add_mem
  · apply span_map cut (A_mem H j)
    intro x y s t h
    rw [cut,onMono_apply,if_neg h.2.2.2.1.ne]
    exact Submodule.zero_mem _
  · apply span_map cut (B_mem H j)
    intro x y s t h
    rw [cut,onMono_apply]
    unfold shapeB at h
    split
    · exact mono_mem (by omega)
    exact Submodule.zero_mem _

theorem bottom (H : Lift G S ∨ Central G S) (j : ℕ) :
    e S j + boundary (e S j) ∈ span a b (fun _ _ s t => s<a ∧ t≤b) := by
  have m : e S j ∈ span a b (fun _ _ s t => s≤a ∧ t≤b) :=
    span_mono (fun _ _ _ _ h => h.2) (e_mem H j)
  refine span_map (Q:=fun _ _ s t => s<a ∧ t≤b) (LinearMap.id + boundary) m ?_
  intro x y s t h
  change mono x y s t + boundary (mono x y s t) ∈ _
  rw [boundary,onMono_apply]
  split
  · rw [CharTwo.add_self_eq_zero]; exact Submodule.zero_mem _
  · rw [add_zero]; exact mono_mem (by omega)

def err (G : B1 a b 1) (S : System a b) (u w j k : ℕ) :=
  M G (xi * e S j * (L u w * cut (e S k)))

theorem high_only (H : Lift G S ∨ Central G S) (u w j k : ℕ) :
    err G S u w j k = M G (xi * boundary (e S j) * (L u w * cut (e S k))) := by
  apply CharTwo.add_eq_zero.mp
  rw [err,← map_add,← add_mul,← mul_add]
  have h : xi * (e S j + boundary (e S j)) ∈ span a b (fun _ _ s t => s≤a ∧ t≤b) :=
    span_mul xi_mem (bottom H j) (by intros; omega)
  have r : L u w * cut (e S k) ∈ span a b (fun _ _ s t => s<a ∧ t<b) :=
    shift_mem (cut_mem H k) (by intros; omega)
  exact free_target G (span_mul h r (by intros; omega))

theorem err_sym (ha : 2 ≤ a) (H : Lift G S ∨ Central G S) (u w j k : ℕ) :
    err G S u w j k = err G S u w k j := by
  rw [high_only H u w j k,high_only H u w k j,cut_coe ha,cut_coe ha]
  apply congrArg (M G)
  ring

#print axioms err_sym
end
end Harborth.ThreeOdd47.Slot.Transfer.Deficit
