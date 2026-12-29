import Even47SlotSpan
import Even47StripTestProducts
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Limits
noncomputable section
variable {a d : ℕ} {D : B1 a d} {ha : 0 < a}

def highC {c : ℕ} (ha : 0 < a) (f : col D c) : Slot a d :=
  fun i p q r => u i ^ (d-1+c) * colVal ha f (s p) (s r) (u q)
def highR {c : ℕ} (ha : 0 < a) (f : row D c) : Slot a d :=
  fun i p q r => s p ^ (a-1+c) * rowVal ha f (u i) (s r) (u q)

inductive Atom (D : B1 a d) (ha : 0 < a) : Slot a d → Prop
  | box (z : Base a d) : Atom D ha (baseMon z)
  | colL (c : Level a d) (f : col D c.val) : Atom D ha (highC ha f)
  | rowL (c : Level a d) (f : row D c.val) : Atom D ha (highR ha f)
  | colR (c : Level a d) (f : col D c.val) : Atom D ha (rev (highC ha f))
  | rowR (c : Level a d) (f : row D c.val) : Atom D ha (rev (highR ha f))

def W (D : B1 a d) (ha : 0 < a) :=
  Submodule.span (K a d) {J : Slot a d | Atom D ha J}

theorem reverse_atom {J : Slot a d} (h : Atom D ha J) : Atom D ha (rev J) := by
  cases h with
  | box z =>
    rw [show rev (baseMon (a:=a) (d:=d) z) = baseMon z.swap by
      funext i p q r; simp only [rev,baseMon,Prod.fst_swap,Prod.snd_swap]; ring]
    exact .box _
  | colL c f => exact .colR c f
  | rowL c f => exact .rowR c f
  | colR c f => exact .colL c f
  | rowR c f => exact .rowL c f

theorem reverse_W {J : Slot a d} (h : J ∈ W D ha) : rev J ∈ W D ha := by
  change flipMap a d J ∈ W D ha
  induction h using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span (reverse_atom h)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem base_in (z : Base a d) {P : Powers → Prop}
    (h : P ⟨z.1.2.val,z.1.1.val,z.2.2.val,z.2.1.val⟩) :
    baseMon z ∈ spanOf (a:=a) (d:=d) P := mon_mem _ h

theorem highC_in {c : ℕ} (ha : 0 < a) (f : col D c) {P : Powers → Prop}
    (hyp : ∀ b h m : ℕ, b+4 < a → h+c+4 < a → m+c+4 < d →
      P ⟨d-1+c,b,m,h⟩) :
    highC ha f ∈ spanOf P := by
  have eq : highC ha f =
      ∑ m : Fin (d-(c+4)), ∑ b : Fin (a-4), ∑ h : Fin (a-(c+4)),
      dc ha f m b.val h.val • mono ⟨d-1+c,b.val,m.val,h.val⟩ := by
    funext i p q r
    simp only [highC,colVal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mono]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  apply Submodule.sum_mem; intro m _
  apply Submodule.sum_mem; intro b _
  apply Submodule.sum_mem; intro h _
  apply Submodule.smul_mem
  exact mon_mem _ (hyp _ _ _ (by omega) (by omega) (by omega))

theorem highR_in {c : ℕ} (ha : 0 < a) (f : row D c) {P : Powers → Prop}
    (hyp : ∀ b h m : ℕ, b+4 < d → h+c+4 < a → m+c+4 < d →
      P ⟨b,a-1+c,m,h⟩) :
    highR ha f ∈ spanOf P := by
  have eq : highR ha f =
      ∑ h : Fin (a-(c+4)), ∑ b : Fin (d-4), ∑ m : Fin (d-(c+4)),
      br ha f h b.val m.val • mono ⟨b.val,a-1+c,m.val,h.val⟩ := by
    funext i p q r
    simp only [highR,rowVal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mono]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  apply Submodule.sum_mem; intro h _
  apply Submodule.sum_mem; intro b _
  apply Submodule.sum_mem; intro m _
  apply Submodule.smul_mem
  exact mon_mem _ (hyp _ _ _ (by omega) (by omega) (by omega))

theorem rev_span {P : Powers → Prop} {J : Slot a d}
    (h : J ∈ spanOf (fun e => P e.flip)) : rev J ∈ spanOf P := by
  change flipMap a d J ∈ spanOf P
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨e,he,rfl⟩ := h
    change rev (mono (a:=a) (d:=d) e) ∈ spanOf P
    rw [rev_mono]
    exact mon_mem _ he
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem safe_W {J : Slot a d} (h : J ∈ W D ha) : J ∈ spanOf (safe a d) := by
  refine Submodule.span_le.mpr ?_ h
  intro x hx
  change Atom D ha x at hx
  cases hx with
  | box z => apply base_in; simp only [safe]; omega
  | colL c f => apply highC_in; intros; simp only [safe]; omega
  | rowL c f => apply highR_in; intros; simp only [safe]; omega
  | colR c f => apply rev_span; apply highC_in; intros; simp only [safe,Powers.flip]; omega
  | rowR c f => apply rev_span; apply highR_in; intros; simp only [safe,Powers.flip]; omega

#print axioms safe_W
end
end Harborth.Even47.Ordered
