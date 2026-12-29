import TwoEven47RecoverLiftBase

/-! R95 §6.5. The largest occupied level survives modulo the three central spaces. -/
namespace Harborth.TwoEven47.Positive.LiftFamily
open Even47 Even47.Ordered Even47.Path Finset Grid Special
noncomputable section
variable {a d : ℕ} {D : B1 a d} (F : LiftFamily D)
set_option maxHeartbeats 900000

def component (x : Tails D) (j : Level a d) (i : ℕ) :=
  V a d ^ i * F.eA j i (x j).1 + flipMap a d (V a d ^ i * F.eB j i (x j).2)

def lift : Tails D →ₗ[K a d] Slot a d where
  toFun x := ∑ j : Level a d, ∑ i ∈ range (j.val+1), F.component x j i
  map_add' := by
    intro x y
    simp only [component,Pi.add_apply,Prod.fst_add,Prod.snd_add,map_add,mul_add,
      sum_add_distrib]
    abel
  map_smul' := by
    intro c x
    simp only [component,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,map_smul,
      mul_smul_comm,smul_add,smul_sum,RingHom.id_apply]

theorem lift_apply (x : Tails D) :
    F.lift x = ∑ j : Level a d, ∑ i ∈ range (j.val+1),
      (V a d ^ i * F.eA j i (x j).1 + rev (V a d ^ i * F.eB j i (x j).2)) := rfl

theorem component_band (x : Tails D) (j : Level a d) (i : ℕ) (hi : i ≤ j.val) :
    F.component x j i ∈ spanOf (band a d i i) := by
  refine Submodule.add_mem _ (lift_span ?_ (raisedA (F.shapeA j i hi _) hi))
    (lift_span ?_ (raisedB (F.shapeB j i hi _) hi)) <;> unfold band support <;> intros <;> omega

theorem caps : LinearMap.range F.lift ≤ spanOf (support a d) := by
  rintro _ ⟨x,rfl⟩
  change (∑ j : Level a d, ∑ i ∈ range (j.val+1), F.component x j i) ∈ _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro i hi
  exact lift_span (fun _ e => e.1) (F.component_band x j i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem isolate (x : Tails D) (hx : F.lift x ∈ center D) (j : Level a d)
    (high : ∀ k : Level a d, x k ≠ 0 → k.val ≤ j.val) (P : Powers → Prop)
    (low : ∀ i < j.val, ∀ e, band a d i i e → ¬P e) :
    select a d P (F.component x j j.val) = 0 := by
  have h := select_out (Q:=P) (center_band D hx) (fun e he =>
    ⟨he.1,low 0 (mem_Icc.mp j.property).1 e he⟩)
  change select a d P (∑ k : Level a d, ∑ i ∈ range (k.val+1), F.component x k i) = 0 at h
  rw [map_sum,sum_eq_single_of_mem j (mem_univ _)] at h
  · rw [map_sum,sum_eq_single_of_mem j.val (mem_range.mpr (Nat.lt_succ_self _))] at h
    · exact h
    intro i hi ne
    have l := mem_range.mp hi
    exact select_out (F.component_band x j i (by omega)) (fun e he => ⟨he.1,low i (by omega) e he⟩)
  intro k _ ne
  by_cases z : x k = 0
  · simp [component,z]
  have lt := lt_of_le_of_ne (high k z) (fun e => ne (Subtype.ext e))
  rw [map_sum]
  apply sum_eq_zero
  intro i hi
  have l := mem_range.mp hi
  exact select_out (F.component_band x k i (by omega)) (fun e he => ⟨he.1,low i (by omega) e he⟩)

theorem recover (hd : 0 < d) (x : Tails D) (hx : F.lift x ∈ center D) : x = 0 := by
  classical
  by_contra ne
  let U := univ.filter fun j : Level a d => x j ≠ 0
  have hu : U.Nonempty := by
    obtain ⟨j,e⟩ := Function.ne_iff.mp ne
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image U Subtype.val hu
  have high : ∀ k : Level a d, x k ≠ 0 → k.val ≤ j.val :=
    fun k hk => hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  have lo := (mem_Icc.mp j.property).1
  have l := F.isolate x hx j high (gradeA a d j.val) (by unfold band gradeA;intros;omega)
  have r := F.isolate x hx j high (gradeB a d j.val) (by unfold band gradeB;intros;omega)
  have ha := raisedA (F.shapeA j j.val le_rfl (x j).1) le_rfl
  have hb := raisedB (F.shapeB j j.val le_rfl (x j).2) le_rfl
  rw [component,map_add,select_id ha (fun _ h => ⟨h.1.1,h.2⟩),
    select_out hb (fun _ h => ⟨h.1.1,by unfold gradeA;unfold band at h;omega⟩),add_zero] at l
  rw [component,map_add,select_id hb (fun _ h => ⟨h.1.1,h.2⟩),
    select_out ha (fun _ h => ⟨h.1.1,by unfold gradeB;unfold band at h;omega⟩),zero_add] at r
  have ea := V_inj j.val l
  rw [F.topA] at ea
  have eb : V a d ^ j.val * F.eB j j.val (x j).2 = 0 := by
    have e := congrArg (flipMap a d) r
    rw [map_zero] at e
    exact e
  apply (mem_filter.mp hj).2
  apply Prod.ext
  · exact Subtype.ext (read_A (x j).1.property hd ea)
  · apply F.topB j
    change F.eB j j.val (x j).2 = F.eB j j.val 0
    rw [map_zero]
    exact V_inj j.val eb

#print axioms caps
#print axioms recover
end
end Harborth.TwoEven47.Positive.LiftFamily
