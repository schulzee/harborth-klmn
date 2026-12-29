import TwoEven47GridJoin
import TwoEven47GridTail
import TwoEven47GridRead
import TwoEven47GridExtract

/-! R95 §6.5. The corrected coefficient spaces and their two disjoint grades. -/
namespace Harborth.TwoEven47.Positive
open Even47 Even47.Limits Even47.Ordered Even47.Path Finset Grid Special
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

#print axioms read_A
#print axioms V_inj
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

#print axioms raisedA
#print axioms raisedB
end
end Harborth.TwoEven47.Positive
