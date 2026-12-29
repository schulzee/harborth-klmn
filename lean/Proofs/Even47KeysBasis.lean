import Even47KeysHalf
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def recover {k : Type} [Field k] {n : ℕ} (x : Fin n → k) (m : ℕ) (i : Fin n) :=
  if h : m < n then (Matrix.vandermonde x)⁻¹ ⟨m,h⟩ i else 0

theorem recover_power {k : Type} [Field k] {n : ℕ} {x : Fin n → k}
    (hx : Function.Injective x) (m : ℕ) {e : ℕ} (he : e < n) :
    ∑ i, recover x m i * x i ^ e = if m = e then 1 else 0 := by
  by_cases hm : m < n
  · have h := Matrix.nonsing_inv_mul (Matrix.vandermonde x)
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
    have t := congrArg (fun M : Matrix (Fin n) (Fin n) k => M ⟨m,hm⟩ ⟨e,he⟩) h
    simpa [recover,hm,Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply] using t
  · simp [recover,hm,show m ≠ e by omega]

def decode (a d : ℕ) (e : Powers) : Slot a d →ₗ[K a d] K a d where
  toFun J := ∑ i, ∑ p, ∑ q, ∑ r,
    recover (u (a:=a)) e.u i * recover (s (d:=d)) e.s p *
    recover (u (a:=a)) e.v q * recover (s (d:=d)) e.y r * J i p q r
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

open Classical in
theorem decode_mono (e f : Powers) (hf : supported a d f) :
    decode a d e (mono f) = if e = f then 1 else 0 := by
  obtain ⟨_,hf⟩ := hf
  have h := bounds hf
  have eq : decode a d e (mono f) =
      (∑ i, recover (u (a:=a) (d:=d)) e.u i * u i ^ f.u) *
      (∑ p, recover (s (a:=a) (d:=d)) e.s p * s p ^ f.s) *
      (∑ q, recover (u (a:=a) (d:=d)) e.v q * u q ^ f.v) *
      (∑ r, recover (s (a:=a) (d:=d)) e.y r * s r ^ f.y) := by
    rw [mul_assoc (_ : K a d) (_ : K a d) (∑ r, recover (s (a:=a) (d:=d)) e.y r * s r ^ f.y),mul_assoc]
    simp only [decode,LinearMap.coe_mk,AddHom.coe_mk,mono,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq,recover_power u_injective _ (by omega),recover_power s_injective _ (by omega),
    recover_power u_injective _ (by omega),recover_power s_injective _ (by omega)]
  cases e; cases f
  simp [Powers.mk.injEq,mul_ite]
  split_ifs <;> simp_all

theorem decode_rev (h : J ∈ W D ha) (e : Powers) :
    decode a d e (rev J) = decode a d e.flip J := by
  change decode a d e (flipMap a d J) = _
  replace h := supported_W h
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨f,hf,rfl⟩ := he
    change decode a d e (rev (mono f)) = _
    have hflip : supported a d f.flip := by
      obtain ⟨z,hz⟩ := hf
      cases z with
      | box => exact ⟨.box, by simp only [allowed,Powers.flip] at *; omega⟩
      | colL c => exact ⟨.colR c, by simp only [allowed,Powers.flip] at *; omega⟩
      | colR c => exact ⟨.colL c, by simp only [allowed,Powers.flip] at *; omega⟩
      | rowL c => exact ⟨.rowR c, by simp only [allowed,Powers.flip] at *; omega⟩
      | rowR c => exact ⟨.rowL c, by simp only [allowed,Powers.flip] at *; omega⟩
    rw [rev_mono,decode_mono _ _ hflip,decode_mono _ _ hf]
    have iff : e = f.flip ↔ e.flip = f :=
      ⟨fun h => congrArg Powers.flip h, fun h => congrArg Powers.flip h⟩
    split <;> split <;> first | rfl | tauto
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,map_smul,map_smul,hx]

open Classical in
def allTerms (a d : ℕ) :=
  (((range (2*d)) ×ˢ (range (2*a)) ×ˢ (range (2*d)) ×ˢ (range (2*a))).image
    (fun z => Powers.mk z.1 z.2.1 z.2.2.1 z.2.2.2)).filter (supported a d)

theorem mem_allTerms {e : Powers} : e ∈ allTerms a d ↔ supported a d e := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨z,h⟩ := h
  have h0 := bounds h
  exact mem_image.mpr ⟨(e.u,e.s,e.v,e.y),by simp only [mem_product,mem_range];omega,rfl⟩

theorem allTerms_flip {e : Powers} (he : e ∈ allTerms a d) : e.flip ∈ allTerms a d := by
  rw [mem_allTerms] at he ⊢
  obtain ⟨z,hz⟩ := he
  cases z with
  | box => exact ⟨.box, by simp only [allowed,Powers.flip] at *; omega⟩
  | colL c => exact ⟨.colR c, by simp only [allowed,Powers.flip] at *; omega⟩
  | colR c => exact ⟨.colL c, by simp only [allowed,Powers.flip] at *; omega⟩
  | rowL c => exact ⟨.rowR c, by simp only [allowed,Powers.flip] at *; omega⟩
  | rowR c => exact ⟨.rowL c, by simp only [allowed,Powers.flip] at *; omega⟩

theorem reconstruct (h : J ∈ W D ha) :
    ∑ e ∈ allTerms a d, decode a d e J • mono e = J := by
  classical
  replace h := supported_W h
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    rw [sum_eq_single_of_mem e (mem_allTerms.mpr he)]
    · simp [decode_mono e e he]
    · intro t _ ht
      simp [decode_mono t e he,ht]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,add_smul,sum_add_distrib,hx,hy]
  | smul c x _ hx =>
    simp only [map_smul,smul_eq_mul,← smul_smul,← Finset.smul_sum,hx]

#print axioms reconstruct
#print axioms decode_rev
end
end Harborth.Even47.Ordered
