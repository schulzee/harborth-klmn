import Even47KeysBasis
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1000000

def diagDecode (a d : ℕ) (e : Powers) : Slot a d →ₗ[K a d] K a d where
  toFun J := ∑ i, ∑ p, recover (u (a:=a)) (e.u+e.v) i *
    recover (s (d:=d)) (e.s+e.y) p * J i p i p
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

open Classical in
theorem diag_mono {e f : Powers} (he : e.flip = e) (hf : f.flip = f)
    (ht : supported a d f) :
    diagDecode a d e (mono f) = if e = f then 1 else 0 := by
  obtain ⟨_,ht⟩ := ht
  have h := bounds ht
  have eq : diagDecode a d e (mono f) =
      (∑ i, recover (u (a:=a) (d:=d)) (e.u+e.v) i * u i ^ (f.u+f.v)) *
      (∑ p, recover (s (a:=a) (d:=d)) (e.s+e.y) p * s p ^ (f.s+f.y)) := by
    simp only [diagDecode,LinearMap.coe_mk,AddHom.coe_mk,mono,sum_mul]
    simp only [mul_sum,pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq,recover_power u_injective _ (by omega),recover_power s_injective _ (by omega)]
  cases e; cases f
  simp only [Powers.flip,Powers.mk.injEq] at he hf ⊢
  split_ifs <;> first | rfl | omega | simp

theorem fixed_vanish (S : Finset Powers) (f : Powers → K a d)
    (hs : ∀ e ∈ S, supported a d e ∧ e.flip = e)
    (zero : ∀ i p, (∑ e ∈ S, f e • (mono e : Slot a d)) i p i p = 0) :
    ∑ e ∈ S, f e • (mono e : Slot a d) = 0 := by
  classical
  apply sum_eq_zero
  intro e he
  have h : diagDecode a d e (∑ z ∈ S, f z • mono z) = 0 := by
    simp only [diagDecode,LinearMap.coe_mk,AddHom.coe_mk,zero,mul_zero,sum_const_zero]
  rw [map_sum,sum_eq_single_of_mem e he] at h
  · rw [map_smul,diag_mono (hs e he).2 (hs e he).2 (hs e he).1,if_pos rfl,
      smul_eq_mul,mul_one] at h
    rw [h,zero_smul]
  · intro z hz hne
    rw [map_smul,diag_mono (hs e he).2 (hs z hz).2 (hs z hz).1,if_neg hne.symm,smul_zero]

/-- Stage zero. The half selects one exponent from each off-diagonal pair
and uses its original coefficient. Vanishing at crossings is unnecessary. -/
theorem initial_half (h : J ∈ W D ha) (sym : rev J = J) (diag : ∀ i p, J i p i p = 0) :
    ∃ T ⊆ allTerms a d, (∀ e ∈ T, e.flip ≠ e) ∧
      (∀ e ∈ allTerms a d, e.flip ≠ e → (e.flip ∈ T ↔ e ∉ T)) ∧
      let N : Slot a d := ∑ e ∈ T, decode a d e J • mono e
      N + rev N = J ∧ H D (wz a d * J * N) = 0 := by
  classical
  let S := (allTerms a d).filter fun e => e.flip ≠ e
  let f := fun e => decode a d e J
  have alt (e : Powers) (he : e ∈ S) : e.flip ∈ S ∧ e.flip ≠ e ∧ f e.flip = f e := by
    obtain ⟨ht,hn⟩ := mem_filter.mp he
    exact ⟨mem_filter.mpr ⟨allTerms_flip ht,Ne.symm hn⟩,hn,
      (decode_rev h e).symm.trans (congrArg (decode a d e) sym)⟩
  obtain ⟨T,ht,sel,hn,hkey⟩ := oriented h S f
    (fun _ he => mem_allTerms.mp (mem_filter.mp he).1) alt
  refine ⟨T,ht.trans (filter_subset _ _),fun e he => (alt e (ht he)).2.1,
    fun e he hne => sel e (mem_filter.mpr ⟨he,hne⟩),hn.trans ?_,hkey⟩
  let N : Slot a d := ∑ e ∈ T, f e • mono e
  let U := (allTerms a d).filter fun e => ¬e.flip ≠ e
  have eq : (∑ e ∈ S, f e • mono e) + (∑ e ∈ U, f e • mono e) = J :=
    (sum_filter_add_sum_filter_not (allTerms a d) (fun e => e.flip ≠ e)
      (fun e => f e • mono e)).trans (reconstruct h)
  have z : ∑ e ∈ U, f e • (mono e : Slot a d) = 0 := by
    refine fixed_vanish _ _ (fun e he => ⟨mem_allTerms.mp (mem_filter.mp he).1,
      not_not.mp (mem_filter.mp he).2⟩) ?_
    intro i p
    have ez := diag i p
    rw [← eq,← hn,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply] at ez
    change (N i p i p + N i p i p) + _ = 0 at ez
    rwa [CharTwo.add_self_eq_zero,zero_add] at ez
  rw [z,add_zero] at eq
  exact eq

#print axioms initial_half
end
end Harborth.Even47.Ordered
