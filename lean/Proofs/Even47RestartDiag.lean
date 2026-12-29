import Even47KeysStep
namespace Harborth.Even47.Ordered
open Finset Harborth.EvenStage
noncomputable section
variable {a d m : ℕ} {D : B1 a d} {B : Sequence a d} {U V : Slot a d}
set_option maxHeartbeats 1100000


theorem restart_exchange (D : B1 a d) (h : U ∈ spanOf (colCap d)) (sym : SymRows U)
    (r : A a) {p q : ℕ} (hp : p+q+1 < 2*d) :
    rowTest D (zSlot a d * U) r p q = rowTest D (zSlot a d * U) r q p := by
  let V := zSlot a d * U
  have alt : AltRows V := by
    constructor
    · intro t i j; simp only [V,zSlot,Pi.mul_apply,sym t i j,add_comm]
    · intro t i; simp [V,zSlot,CharTwo.add_self_eq_zero]
  let F := fun i j => u i ^ p * u j ^ q * V i r j r
  have hz : ∑ i, ∑ j, weight u i * weight u j * F i j = 0 := by
    have hw : Wide.WideBound (rowTable r U) := fun x y hxy =>
      le_trans (Nat.le_succ _) (table_cap r h x y hxy)
    have z := Wide.total_moment (u_injective (a:=a) (d:=d)) hw (p+1) q (by omega)
    have w := Wide.total_moment (u_injective (a:=a) (d:=d)) hw p (q+1) (by omega)
    simp_rw [table_eval r h] at z w
    refine Eq.trans ?_ ((congrArg₂ (· + ·) z w).trans (zero_add _))
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro j _
    simp only [F,V,zSlot,Pi.mul_apply,weight_eq,pow_succ]; ring
  change rowTest D V r p q = rowTest D V r q p
  have z := Compare.complement_zero D u r F hz
  have h0 (i) : F i i = 0 := by simp [F,alt.2]
  simp only [h0,mul_zero,sum_const_zero] at z
  apply CharTwo.add_eq_zero.mp
  refine Eq.trans ?_ z
  simp only [rowTest,Compare.row,← sum_add_distrib,F]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [alt.1 r j i];ring

theorem restart_multiplier (D : B1 a d) (h : U ∈ spanOf (colCap d)) (sym : SymRows U)
    (r : A a) (diag : ∀ p < d, rowTest D (zSlot a d * U) r p p = 0)
    (f : Table a d) (hs : Tri.Sym f) (hb : Wide.WideBound f) :
    Compare.row D u r (fun i j => (zSlot a d * U : Slot a d) i r j r * Tri.value f (u i) (u j)) = 0 := by
  let W := fun i j : A d => f i j * rowTest D (zSlot a d * U) r i.val j.val
  have z : ∑ i, ∑ j, W i j = 0 := by
    apply sum_sym_zero
    · intro i j
      unfold W; rw [← hs i j]
      by_cases hf : f i j = 0
      · simp [hf]
      have := hb i j hf
      rw [restart_exchange D h sym r (p:=i.val) (q:=j.val) (by omega)]
    · intro i
      unfold W
      by_cases hf : f i i = 0
      · simp [hf]
      have := hb i i hf
      rw [diag i.val (by omega),mul_zero]
  refine Eq.trans ?_ z
  simp only [Compare.row,Tri.value,W,rowTest,mul_sum]
  have swap (g : A d → A d → A d → A d → K a d) :
      (∑ i, ∑ j ∈ univ.erase i, ∑ p, ∑ q, g i j p q) =
      ∑ p, ∑ q, ∑ i, ∑ j ∈ univ.erase i, g i j p q := by
    have e (i) : (∑ j ∈ univ.erase i, ∑ p, ∑ q, g i j p q) =
        ∑ p, ∑ q, ∑ j ∈ univ.erase i, g i j p q := by
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    simp_rw [e]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  rw [swap]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring


theorem restart_diag (hd : 0 < d) (h : U ∈ spanOf (colCap d)) (sym : SymRows U)
    (diag : ∀ p < d, ∀ r, rowTest D (zSlot a d * U) r p p = 0) : AltRows U := by
  refine ⟨sym,fun r i => ?_⟩
  have hw : Wide.WideBound (rowTable r U) := fun x y hxy =>
    le_trans (Nat.le_succ _) (table_cap r h x y hxy)
  have z := restart_multiplier D h sym r (fun p hp => diag p hp r)
    (rowTable r U) (table_sym r sym) hw
  rw [← table_eval r h]
  apply Compare.row_diagonal D u_injective hd (Compare.independent_columns a d)
    r (table_sym r sym) hw
  refine Eq.trans ?_ z
  apply congrArg (Compare.row D u r)
  funext i j
  rw [table_eval r h]; simp only [Pi.mul_apply,zSlot];ring

#print axioms restart_diag
end
end Harborth.Even47.Ordered
