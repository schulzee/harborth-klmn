import Even47RowDivision
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

open Classical in
theorem decode_total (e f : Powers) {i : ℕ} (hf : totalBox a d i f) :
    decode a d e (mono f) = if e = f then 1 else 0 := by
  unfold totalBox at hf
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

open Classical in
def terms (a d i : ℕ) :=
  (((range (2*d)) ×ˢ (range (2*a)) ×ˢ (range (2*d)) ×ˢ (range (2*a))).image
    (fun z => Powers.mk z.1 z.2.1 z.2.2.1 z.2.2.2)).filter (totalBox a d i)

theorem mem_terms {i : ℕ} {e : Powers} : e ∈ terms a d i ↔ totalBox a d i e := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  unfold totalBox at h
  exact mem_image.mpr ⟨(e.u,e.s,e.v,e.y),by simp only [mem_product,mem_range];omega,rfl⟩

theorem restore {i : ℕ} (h : J ∈ spanOf (totalBox a d i)) :
    ∑ e ∈ terms a d i, decode a d e J • mono e = J := by
  classical
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    rw [sum_eq_single_of_mem e (mem_terms.mpr he)]
    · simp [decode_total e e he]
    · intro t _ ht
      simp [decode_total t e he,ht]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,add_smul,sum_add_distrib,hx,hy]
  | smul c x _ hx =>
    simp only [map_smul,smul_eq_mul,← smul_smul,← Finset.smul_sum,hx]

#print axioms restore
end
end Harborth.Even47.Ordered
