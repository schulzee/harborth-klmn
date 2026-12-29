import Even47StageCut
import Even47LastRows
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def level (a d : ℕ) := min a d - 1

theorem cut_cap {m : ℕ} (h : J ∈ spanOf (cut a d m)) : J ∈ spanOf (colCap d) := by
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨e,he,rfl⟩
  exact mon_mem e he.1

theorem low_coeff (h : J ∈ spanOf (cut a d (level a d))) (r : A a) (p q : A d)
    (hp : d ≤ p.val) : rowTable r J p q = 0 := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    rw [row_coeff r he.1,if_neg]
    unfold cut level at he
    omega
  | zero => simp [rowTable]
  | add j k _ _ hj hk => simp [row_add,hj,hk]
  | smul c j _ hj => simp [row_smul,hj]

def halfIn (d : ℕ) : Fin d ↪ A d where
  toFun p := ⟨p.val,lt_of_lt_of_le p.isLt (Nat.le_mul_of_pos_left d (by decide : 0 < 2))⟩
  inj' := by intro x y h; exact Fin.ext (congrArg (fun i : A d => i.val) h)

theorem half_sum (f : A d → K a d) (h : ∀ i, d ≤ i.val → f i = 0) :
    ∑ i, f i = ∑ i : Fin d, f (halfIn d i) := by
  rw [← sum_map univ (halfIn d) f]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  apply h
  by_contra! lt
  exact hi (mem_map.mpr ⟨⟨i.val,lt⟩,mem_univ _,rfl⟩)

theorem last_box (h : J ∈ spanOf (cut a d (level a d))) (g : SymRows J) (r : A a) :
    ∃ f : Fin d → Fin d → K a d, ∀ b t,
      J b r t r = ∑ i, ∑ j, u b ^ i.val * u t ^ j.val * f i j := by
  refine ⟨fun i j => rowTable r J (halfIn d i) (halfIn d j),?_⟩
  intro b t
  rw [← table_eval r (cut_cap h) b t]
  unfold Harborth.EvenStage.Tri.value
  rw [half_sum _ (fun p hp => by simp [low_coeff h r p _ hp])]
  refine sum_congr rfl fun i _ => ?_
  rw [half_sum _ (fun q hq => by rw [table_sym r g _ q,low_coeff h r q _ hq,zero_mul,zero_mul])]
  refine sum_congr rfl fun j _ => ?_
  rw [show (halfIn d i).val = i.val from rfl,show (halfIn d j).val = j.val from rfl]
  ring

#print axioms last_box
end
end Harborth.Even47.Ordered
