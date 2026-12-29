import Even47KeysLaurent
import Even47Response
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d : ℕ}
set_option maxHeartbeats 1000000

theorem span_repr {P : Powers → Prop} {J : Slot a d} (h : J ∈ spanOf P) :
    ∃ S : Finset Powers, ∃ f : Powers → K a d,
      (∀ z ∈ S, P z) ∧ J = ∑ z ∈ S, f z • mono z := by
  classical
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e,he,rfl⟩ := hx
    exact ⟨{e},fun _ => 1,by simpa,by simp⟩
  | zero => exact ⟨∅,fun _ => 0,by simp,by simp⟩
  | smul c x _ hx =>
    obtain ⟨S,f,hS,rfl⟩ := hx
    exact ⟨S,fun z => c * f z,hS,by simp only [Finset.smul_sum,mul_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨S,f,hS,rfl⟩ := hx
    obtain ⟨T,g,hT,rfl⟩ := hy
    refine ⟨S ∪ T, fun z => (if z ∈ S then f z else 0) + (if z ∈ T then g z else 0),?_,?_⟩
    · intro z hz
      exact (mem_union.mp hz).elim (hS z) (hT z)
    · simp only [add_smul,ite_smul,zero_smul,sum_add_distrib,← sum_filter]
      rw [show (S ∪ T).filter (· ∈ S) = S by ext; simp,
          show (S ∪ T).filter (· ∈ T) = T by ext; simp]

variable (S : Finset Powers) (f : Powers → K a d)

def parts (j : ℕ) := ∑ z ∈ S, f z • columnPart (a:=a) (d:=d) z j

theorem parts_tower {J : Slot a d} (hs : ∀ z ∈ S, colCap d z)
    (rep : J = ∑ z ∈ S, f z • mono z) : Tower J (parts S f) := by
  refine ⟨by simp only [parts,columnPart_zero,rep],
    fun j => Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (columnPart_cap (hs z hz) j),?_⟩
  intro m
  funext i r q t
  simp only [parts,Pi.add_apply,Pi.mul_apply,remainder,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro z _
  conv_lhs => rw [columnPart_div z m]
  simp only [Pi.add_apply,Pi.mul_apply,remainder]
  ring

theorem parts_moment (m p q : ℕ) (hp : p+2 ≤ 2*d) (r : A a) (i : A d) (t : A a) :
    (∑ k, weight u k * parts S f m k r i t * u k ^ p * u i ^ q) =
      ∑ z ∈ S, f z * s r ^ z.s * s t ^ z.y *
        Compare.part (Compare.free u (u i)) m (z.u+p) (z.v+q) := by
  simp only [parts,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,columnPart,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro z _
  rw [← atom_moment hp,mul_sum]
  apply sum_congr rfl; intro k _
  rw [pow_add];ring

#print axioms span_repr
#print axioms parts_tower
#print axioms parts_moment
end
end Harborth.Even47.Ordered
