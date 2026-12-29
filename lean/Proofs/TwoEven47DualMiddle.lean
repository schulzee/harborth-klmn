import TwoEven47DualBase

/-! R95 §10. Reversing slots during axis exchange reverses the arguments
of the middle form. This gives only the weak A tests. -/
namespace Harborth.TwoEven47.Exchange
open Even47 Even47.Ordered Finset Grid
noncomputable section
variable {a b : ℕ} {G : B1 a b} {L : Slot a b}
set_option maxHeartbeats 430000

theorem target_act (G : B1 a b) (L : Slot a b) :
    scalar (Grid.target G L) = Grid.target (Inject.dual G) (act L) := by
  change scalar (viaSum G (rev L)) = viaSum (graph G) (rev (act L))
  simp only [viaSum,map_sum,map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
  have via : scalar (Path.via G p q r t : K a b) = Path.via (graph G) q p t r := by
    rw [Path.via,map_add,sf,sf,add_comm]
    rfl
  have x (p : A a) : scalar (weight (s (d:=b)) p) = weight (u (a:=b)) p := by
    simp only [weight,map_prod,map_inv₀,map_add,sx]
  have y (q : A b) : scalar (weight (u (a:=a)) q) = weight (s (d:=a)) q := by
    simp only [weight,map_prod,map_inv₀,map_add,uy]
  rw [via,x,x,y,y,mul_comm (weight (u (a:=b)) p),mul_right_comm _ (weight (u (a:=b)) r) (weight (s (d:=a)) t)]
  rfl

theorem form_act_rev (G : B1 a b) (J L : Slot a b) :
    Grid.form (Inject.dual G) (act (rev L)) (act (rev J)) = scalar (Grid.form G J L) := by
  change Grid.target (Inject.dual G) (wz b a * act (rev L) * rev (act (rev J))) =
    scalar (Grid.target G (wz a b * J * rev L))
  rw [target_act,map_mul act,map_mul act,wz_act,mul_right_comm]
  rfl

theorem rev_core (h : L ∈ coreSpace a b) : act (rev L) ∈ coreSpace b a := by
  have g : rev L ∈ spanOf (fun e => core a b e.flip) := rev_span h
  exact act_span (by simp only [core,turn,Path.Powers.flip]; intros; omega) g

theorem rev_fringe (h : L ∈ BSpace a b) : act (rev L) ∈ ASpace b a := by
  have g : rev L ∈ spanOf (fun e => fringeB a b e.flip) := rev_span h
  exact act_span (by simp only [fringeA,fringeB,turn,Path.Powers.flip]; intros; omega) g

theorem pull_test {Y : Slot b a} (hy : Y ∈ (coreSpace b a ⊔ ASpace b a : Space b a)) :
    rev (act.symm Y) ∈ (coreSpace a b ⊔ BSpace a b : Space a b) := by
  obtain ⟨j,hj,k,hk,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add act.symm]
  change rev (act.symm j) + rev (act.symm k) ∈ (coreSpace a b ⊔ BSpace a b : Space a b)
  apply Submodule.add_mem_sup
  · apply rev_span
    exact back_span (by simp only [core,turn,Path.Powers.flip]; intros; omega) hj
  · apply rev_span
    exact back_span (by simp only [fringeA,fringeB,turn,Path.Powers.flip]; intros; omega) hk

theorem perptest {X : Space a b}
    {B : Slot a b →ₗ[K a b] Slot a b →ₗ[K a b] K a b} (h : ∀ Y ∈ X, B L Y = 0) :
    L ∈ Grid.perp B X := h

theorem against (h : L ∈ middleB G) (Y : Slot b a) (hy : Y ∈ (coreSpace b a ⊔ ASpace b a : Space b a)) :
    Grid.form (Inject.dual G) (act (rev L)) Y = 0 := by
  have z : ∀ X ∈ (coreSpace a b ⊔ BSpace a b : Space a b), Grid.form G X L = 0 := h.2
  have hz := z _ (pull_test hy)
  have h' := form_act_rev G (rev (act.symm Y)) L
  rw [hz,map_zero,show rev (rev (act.symm Y)) = act.symm Y from rfl,
    RingEquiv.apply_symm_apply] at h'
  exact h'

theorem rev_middleB (h : L ∈ middleB G) :
    act (rev L) ∈ (ASpace b a ⊓ Grid.perp (Grid.form (Inject.dual G))
      (coreSpace b a ⊔ ASpace b a) : Space b a) := by
  exact Submodule.mem_inf.mpr ⟨rev_fringe h.1,perptest (against h)⟩

#print axioms rev_core
#print axioms rev_middleB
end
end Harborth.TwoEven47.Exchange
