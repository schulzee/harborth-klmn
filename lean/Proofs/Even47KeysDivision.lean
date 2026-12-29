import Even47KeysDiag
namespace Harborth.Even47.Ordered
open Finset Harborth.EvenStage
noncomputable section
variable {a d m : ℕ} {D : B1 a d} {B : Sequence a d} {U V : Slot a d}
set_option maxHeartbeats 1100000

def rowTest (D : B1 a d) (V : Slot a d) (r : A a) (p q : ℕ) :=
  Compare.row D u r fun i j => u i ^ p * u j ^ q * V i r j r

theorem row_exchange (D : B1 a d) (h : V ∈ spanOf (colCap d)) (alt : AltRows V)
    (r : A a) {p q : ℕ} (hp : p+q < 2*d) :
    rowTest D V r p q = rowTest D V r q p := by
  let F := fun i j => u i ^ p * u j ^ q * V i r j r
  have hz : ∑ i, ∑ j, weight u i * weight u j * F i j = 0 := by
    have hw : Wide.WideBound (rowTable r V) := fun x y hxy =>
      le_trans (Nat.le_succ _) (table_cap r h x y hxy)
    have z := Wide.total_moment (u_injective (a:=a) (d:=d)) hw p q hp
    simp_rw [table_eval r h] at z
    refine Eq.trans ?_ z
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    unfold F;rw [weight_eq,weight_eq];ring
  have z := Compare.complement_zero D u r F hz
  have h0 (i) : F i i = 0 := by simp [F,alt.2]
  simp only [h0,mul_zero,sum_const_zero] at z
  apply CharTwo.add_eq_zero.mp
  refine Eq.trans ?_ z
  simp only [rowTest,Compare.row,← sum_add_distrib,F]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [alt.1 r j i];ring

theorem sum_sym_zero {k : Type} [Field k] [CharP k 2] (W : A d → A d → k)
    (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0) :
    ∑ i, ∑ j, W i j = 0 := by
  let T := fun i j => if j < i then W i j else 0
  have e (i j) : W i j = T i j + T j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [T,h,not_lt_of_ge h.le,hs i j]
    · subst j; simp [T,hd]
    · simp [T,h,not_lt_of_ge h.le]
  simp_rw [e,sum_add_distrib]
  rw [sum_comm,CharTwo.add_self_eq_zero]

theorem symmetric_multiplier (D : B1 a d) (h : V ∈ spanOf (colCap d)) (alt : AltRows V)
    (r : A a) (diag : ∀ p < d, rowTest D V r p p = 0)
    (f : Table a d) (hs : Tri.Sym f) (hb : Wide.WideBound f) :
    Compare.row D u r (fun i j => V i r j r * Tri.value f (u i) (u j)) = 0 := by
  let W := fun i j : A d => f i j * rowTest D V r i.val j.val
  have z : ∑ i, ∑ j, W i j = 0 := by
    apply sum_sym_zero
    · intro i j
      unfold W; rw [← hs i j]
      by_cases hf : f i j = 0
      · simp [hf]
      have := hb i j hf
      rw [row_exchange D h alt r (p:=i.val) (q:=j.val) (by omega)]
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

theorem next_alt (hd : 0 < d) (hV : V ∈ spanOf (colCap d)) (hU : U ∈ spanOf (colCap d))
    (alt : AltRows V) (div : V = zSlot a d * U + remainder V)
    (diag : ∀ p < d, ∀ r, rowTest D V r p p = 0) : AltRows U := by
  have hs := next_sym alt div
  refine ⟨hs,fun r i => ?_⟩
  have hw : Wide.WideBound (rowTable r U) := fun x y hxy =>
    le_trans (Nat.le_succ _) (table_cap r hU x y hxy)
  have z := symmetric_multiplier D hV alt r (fun p hp => diag p hp r)
    (rowTable r U) (table_sym r hs) hw
  rw [← table_eval r hU]
  apply Compare.row_diagonal D u_injective hd (Compare.independent_columns a d)
    r (table_sym r hs) hw
  refine Eq.trans ?_ z
  apply congrArg (Compare.row D u r)
  funext i j
  have eq := congrFun (congrFun (congrFun (congrFun div i) r) j) r
  simp only [Pi.add_apply,Pi.mul_apply,zSlot,remainder,alt.2,add_zero] at eq
  rw [table_eval r hU,eq];ring

#print axioms next_alt
end
end Harborth.Even47.Ordered
