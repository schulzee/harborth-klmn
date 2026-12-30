import Harborth.OneGrid.EvenSpace.Free
import Harborth.OneGrid.EvenSpace.Divide
import Harborth.OneGrid.EvenSpace.Move

/-!
# One grid: lifts for an even grid: Recover
Paper: Section `sec:lifts`.
Parts: RecoverLiftBase, RecoverLift. Last result: `recover`.
-/

/-! ### RecoverLiftBase -/
section
namespace Harborth.EvenGrid.Positive
open Common Common.Limits Common.Ordered Common.Path Finset Grid Special
noncomputable section
variable {a d j i : ℕ} {D : B1 a d}
set_option maxHeartbeats 900000

def ShapeA (a d j i : ℕ) (e : Powers) : Prop :=
  e.u+j < d ∧ ((e.s+j+2 ≤ a ∧ e.y < a ∧ e.v+1 = d) ∨
    (e.s+i < a ∧ e.s+2 ≤ a ∧ e.y+1 = a ∧ e.v+2 ≤ d))

def ShapeB (a d j i : ℕ) (e : Powers) : Prop :=
  e.s+j < a ∧ ((e.u+j+2 ≤ d ∧ e.v < d ∧ e.y+1 = a) ∨
    (e.u+i < d ∧ e.u+2 ≤ d ∧ e.v+1 = d ∧ e.y+2 ≤ a))

structure LiftFamily (D : B1 a d) where
  eA : ∀ j : Level a d, ℕ → ↥(limA D j.val) →ₗ[K a d] Slot a d
  eB : ∀ j : Level a d, ℕ → ↥(limB D j.val) →ₗ[K a d] Slot a d
  shapeA : ∀ j i, i ≤ j.val → ∀ x, eA j i x ∈ spanOf (ShapeA a d j.val i)
  shapeB : ∀ j i, i ≤ j.val → ∀ x, eB j i x ∈ spanOf (ShapeB a d j.val i)
  topA : ∀ j x, eA j j.val x = X a d j.val x.val + Y a d j.val x.val
  topB : ∀ j, Function.Injective (eB j j.val)

theorem read_A {v : Small a d j} (h : v ∈ limA D j) (hd : 0 < d)
    (e : X a d j v + Y a d j v = 0) : v = 0 := by
  have ds : Disjoint (ASpace a d) (coreSpace a d ⊔ BSpace a d) := by
    have l : coreSpace a d ⊔ BSpace a d ≤
        spanOf (fun e => core a d e ∨ fringeB a d e) :=
      sup_le (lift_span fun _ => Or.inl) (lift_span fun _ => Or.inr)
    refine Disjoint.mono_right l (Grid.disjoint ?_ ?_ ?_) <;>
      simp only [core,support,fringeA,fringeB] <;> intros <;> omega
  have hx : X a d j v = 0 := by
    apply Submodule.disjoint_def.mp ds _ (X_box v hd)
    rw [eq_neg_of_add_eq_zero_left e]
    exact Submodule.neg_mem _ (hi_support a d (Y_box v))
  rw [hx,zero_add] at e
  exact read_pair h hx e

def gradeA (a d i : ℕ) (e : Powers) :=
  e.y < a+i ∧ e.v < d+i ∧ (e.y+1 = a+i ∨ e.v+1 = d+i)

def gradeB (a d i : ℕ) (e : Powers) :=
  e.s < a+i ∧ e.u < d+i ∧ (e.s+1 = a+i ∨ e.u+1 = d+i)

def band (a d i j : ℕ) (e : Powers) :=
  support a d e ∧ e.y < a+i ∧ e.v < d+i ∧ e.s < a+j ∧ e.u < d+j

def raise (i : ℕ) (e : Powers) : Powers := ⟨e.u,e.s,e.v+i,e.y+i⟩

theorem V_power (i : ℕ) (e : Powers) :
    V a d ^ i * mono e = mono (raise i e) := by
  funext q p t r
  simp only [V,Pi.mul_apply,Pi.pow_apply,mono,raise,pow_add,mul_pow]
  ring

theorem V_inj (i : ℕ) {J : Slot a d} (h : V a d ^ i * J = 0) : J = 0 := by
  funext q p t r
  have e : (s (d:=d) r * u (a:=a) t)^i * J q p t r = 0 :=
    congrFun (congrFun (congrFun (congrFun h q) p) t) r
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (mul_ne_zero (s_ne r) (u_ne t)))

theorem raisedA {J : Slot a d} (h : J ∈ spanOf (ShapeA a d j i)) (hi : i ≤ j) :
    V a d ^ i * J ∈ spanOf (fun e => band a d i 0 e ∧ gradeA a d i e) := by
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨e,p,rfl⟩ := m
    rw [V_power]
    apply mon_mem
    unfold ShapeA at p
    simp only [band,support,raise,gradeA]
    omega
  | zero => simp
  | add _ _ _ _ u v => rw [mul_add];exact Submodule.add_mem _ u v
  | smul c _ _ u => rw [mul_smul_comm];exact Submodule.smul_mem _ _ u

theorem raisedB {J : Slot a d} (h : J ∈ spanOf (ShapeB a d j i)) (hi : i ≤ j) :
    flipMap a d (V a d ^ i * J) ∈ spanOf (fun e => band a d 0 i e ∧ gradeB a d i e) := by
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨e,p,rfl⟩ := m
    rw [V_power]
    change rev (mono _) ∈ _
    rw [rev_mono]
    apply mon_mem
    unfold ShapeB at p
    simp only [band,support,raise,gradeB,Powers.flip]
    omega
  | zero => simp
  | add _ _ _ _ u v => rw [mul_add,map_add];exact Submodule.add_mem _ u v
  | smul c _ _ u => rw [mul_smul_comm,map_smul];exact Submodule.smul_mem _ _ u

theorem center_band (D : B1 a d) : center D ≤ spanOf (band a d 0 0) := by
  refine sup_le (sup_le (lift_span ?_) (inf_le_left.trans (lift_span ?_)))
    (inf_le_left.trans (lift_span ?_)) <;>
    simp only [core,fringeA,fringeB,band,support] <;> intros <;> omega

theorem select_id {J : Slot a d} {P Q : Powers → Prop} (h : J ∈ spanOf P)
    (k : ∀ e, P e → support a d e ∧ Q e) : select a d Q J = J := by
  classical
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨e,p,rfl⟩ := m
    rw [select_mono (k e p).1,if_pos (k e p).2]
  | zero => simp
  | add _ _ _ _ u v => rw [map_add,u,v]
  | smul c _ _ u => rw [map_smul,u]

theorem select_out {J : Slot a d} {P Q : Powers → Prop} (h : J ∈ spanOf P)
    (k : ∀ e, P e → support a d e ∧ ¬Q e) : select a d Q J = 0 := by
  classical
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨e,p,rfl⟩ := m
    rw [select_mono (k e p).1,if_neg (k e p).2]
  | zero => simp
  | add _ _ _ _ u v => rw [map_add,u,v,zero_add]
  | smul c _ _ u => rw [map_smul,u,smul_zero]

end
end Harborth.EvenGrid.Positive
end

/-! ### RecoverLift -/
section
namespace Harborth.EvenGrid.Positive.LiftFamily
open Common Common.Ordered Common.Path Finset Grid Special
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

end
end Harborth.EvenGrid.Positive.LiftFamily
end
