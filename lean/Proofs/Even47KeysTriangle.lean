import Even47KeysDivision
namespace Harborth.Even47.Ordered
open Finset Harborth.EvenStage Harborth.Even47.Path
noncomputable section
variable {a d : ℕ} {D : B1 a d} {U V : Slot a d}
set_option maxHeartbeats 1100000

theorem fixed_coeff (h : U ∈ spanOf (colCap d)) (alt : AltRows U)
    (r : A a) (p : A d) : rowTable r U p p = 0 := by
  let f := rowTable r U
  have diagonal (i : A d) : ∑ x, f x x * u (a:=a) i ^ (x.val+x.val) = 0 := by
    have h0 := (table_eval r h i i).trans (alt.2 r i)
    have z := sum_sym_zero (d:=d) (k:=K a d)
      (fun x y => if x=y then 0 else f x y * u i ^ x.val * u i ^ y.val)
      (by
        intro x y
        by_cases e : x=y
        · subst y; rfl
        · rw [if_neg e,if_neg (Ne.symm e),show f x y = f y x from table_sym r alt.1 x y];ring)
      (by simp)
    refine Eq.trans ?_ (show Tri.value f (u i) (u i) + _ = 0 from
      (congrArg₂ (· + ·) h0 z).trans (zero_add _))
    rw [Tri.value,← sum_add_distrib]
    apply sum_congr rfl; intro x _
    rw [← sum_add_distrib,sum_eq_single_of_mem x (mem_univ _)]
    · simp [pow_add,mul_assoc]
    · intro y _ hy
      simp [Ne.symm hy,CharTwo.add_self_eq_zero]
  have z : ∑ i, recover (u (a:=a) (d:=d)) (p.val+p.val) i *
      (∑ x, f x x * u i ^ (x.val+x.val)) = 0 := by simp_rw [diagonal,mul_zero,sum_const_zero]
  simp only [mul_sum] at z
  rw [sum_comm] at z
  have term (x : A d) : ∑ i, recover (u (a:=a) (d:=d)) (p.val+p.val) i *
      (f x x * u i ^ (x.val+x.val)) = if p=x then f x x else 0 := by
    by_cases hx : f x x = 0
    · simp [hx]
    have hcap := table_cap r h x x hx
    conv_lhs =>
      arg 2; ext; rw [mul_left_comm]
    rw [← mul_sum,recover_power u_injective _ (by omega)]
    by_cases e : p = x
    · subst x; simp
    · have ne : p.val+p.val ≠ x.val+x.val := fun he => e (Fin.ext (by omega))
      rw [if_neg ne,if_neg e,mul_zero]
  simpa only [term,sum_ite_eq,mem_univ,if_true] using z

def lower (a d : ℕ) (S : Finset Powers) (f : Powers → K a d) : Slot a d :=
  ∑ z ∈ S with z.v < z.u, f z • mono z

theorem sum_cap (S : Finset Powers) (f : Powers → K a d) (hs : ∀ z ∈ S, colCap d z) :
    (∑ z ∈ S, f z • mono z) ∈ spanOf (a:=a) (d:=d) (colCap d) := by
  exact Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (mon_mem z (hs z hz))

theorem lower_cap (S : Finset Powers) (f : Powers → K a d) (hs : ∀ z ∈ S, colCap d z) :
    lower a d S f ∈ spanOf (colCap d) :=
  sum_cap _ _ (fun z hz => hs z (mem_filter.mp hz).1)

theorem lower_table (S : Finset Powers) (f : Powers → K a d) (hs : ∀ z ∈ S, colCap d z)
    (r : A a) (i j : A d) :
    rowTable r (lower a d S f) i j =
      if j < i then rowTable r (∑ z ∈ S, f z • mono z) i j else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lower,rowTable]
  | @insert z S hz ih =>
    have h := hs z (mem_insert_self _ _)
    have eq := ih (fun x hx => hs x (mem_insert_of_mem hx))
    rw [sum_insert hz,row_add,row_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      row_coeff r h]
    unfold lower at eq ⊢
    rw [filter_insert]
    by_cases ht : z.v < z.u
    · rw [if_pos ht,sum_insert (by simp [hz]),row_add,row_smul,Pi.add_apply,Pi.add_apply,
        Pi.smul_apply,Pi.smul_apply,row_coeff r h,eq]
      by_cases hji : j < i
      · simp [hji]
      · have ne : ¬(i.val=z.u ∧ j.val=z.v) := fun hh => hji (show j.val < i.val by rw [hh.1,hh.2]; exact ht)
        rw [if_neg ne,if_neg hji];simp [hji]
    · rw [if_neg ht,eq]
      by_cases hji : j < i
      · have ne : ¬(i.val=z.u ∧ j.val=z.v) := fun hh => ht (by rw [← hh.1,← hh.2]; exact hji)
        rw [if_neg ne,if_pos hji];simp [hji]
      · simp [hji]

theorem lower_half (S : Finset Powers) (f : Powers → K a d) (hs : ∀ z ∈ S, colCap d z)
    (alt : AltRows U) (rep : U = ∑ z ∈ S, f z • mono z) (r : A a) (i j : A d) :
    lower a d S f i r j r + lower a d S f j r i r = U i r j r := by
  subst U
  have h := sum_cap S f hs
  have g := lower_cap S f hs
  rw [← table_eval r g,← table_eval r g,← table_eval r h]
  unfold Tri.value
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [lower_table S f hs,lower_table S f hs,table_sym r alt.1 y x]
  rcases lt_trichotomy x y with e|e|e
  · rw [if_neg (not_lt_of_ge e.le),if_pos e];ring
  · subst y; simp [fixed_coeff h alt]
  · rw [if_pos e,if_neg (not_lt_of_ge e.le)];ring

#print axioms lower_half
end
end Harborth.Even47.Ordered
