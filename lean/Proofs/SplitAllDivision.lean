import OddTwoLateInduct
import BundleAllColumn
import SevenRowLocal

/-! Card 129 §5.2. The divided array keeps arbitrary slot counts.
Each division lowers the row sum cap and both mixed caps. -/
namespace Harborth.EvenStage.BundleAll.Vertical
open Harborth.BasePaper.Spoke OrderOne.Shift
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d m n i : ℕ} {J B : Array4 K m n}
set_option maxHeartbeats 1800000

def Cap (a d i : ℕ) (J : Array4 K m n) :=
  ∀ f g e h, J f g e h ≠ 0 → f.val < d ∧ g.val < d ∧
    e.val + h.val + i + 2 ≤ 2*a ∧ f.val+h.val+i+3 ≤ a+d ∧ e.val+g.val+i+3 ≤ a+d

def Div (J B : Array4 K m n) := ∀ u s v y, value J u s v y = (s+y)*value B u s v y

variable (D : Data K (2*a+1) (2*d))

def Common (J : Array4 K m n) := ∀ p u v, value J u (D.x p) v (D.x p) = 0
def E (J : Array4 K m n) (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => (u+v)*value J u s v y*u^p*v^q*s^k*y^l)
def Small (J : Array4 K m n) :=
  ∀ p q k l : ℕ, p+2 ≤ d → q < d → k ≤ a → k+l ≤ 2*a → E D J p q k l = 0
def Square (J : Array4 K m n) :=
  ∀ p k l : ℕ, p < d → k ≤ a → l ≤ a → E D J p p k l = 0

open Extract Seven
lemma box_eval (J : Array4 K m n) (u s v y : K) :
    value J u s v y = Extract.val J u s v y := by
  simp only [value,OrderOne.Shift.val,Extract.val]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

variable [CharP K 2] [Infinite K]

lemma slice_symm {A B : Extract.Box K (m+1) (n+1)} (sy : Symm A)
    (eq : ∀ u s v y, Extract.val A u s v y = (s+y)*Extract.val B u s v y) : Symm B := by
  have h : B - flipBox B = 0 := by
    apply val_off
    intro u s v y _ ne
    have t : Extract.val B u s v y = Extract.val (flipBox B) u s v y := by
      rw [flip_eval]
      apply mul_left_cancel₀ (add_ne ne)
      rw [← eq,add_comm s y,← eq,← flip_eval A]
      rw [show flipBox A = A from funext fun f => funext fun g =>
        funext fun e => funext fun h => (sy f g e h).symm]
    simpa only [Extract.val, Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr t
  have z := sub_eq_zero.mp h
  exact fun f g e h => congrFun (congrFun (congrFun (congrFun z f) g) e) h


theorem divide (c : Cap a d i J) (sy : Symm J) (z : Common D J) :
    ∃ B, Div J B ∧ Cap a d (i+1) B ∧ Symm B := by
  let x (j : Fin (m+1)) := Infinite.natEmbedding K j.val
  have hx : Function.Injective x := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have step (f g : Fin (m+1)) :
      ∃ B : Slice K (n+1), Step (padSlice (J f g)) B := by
    apply Extract.divide _ D.hx (by omega)
    · intro r t ne
      obtain ⟨p,q,hp,hq,nz⟩ := pad_hit ne
      have := (c f g p q nz).2.2.1
      omega
    intro r
    rw [pad_eval]
    refine Extract.both hx le_rfl
      (A:=fun f g => at2 (J f g) (D.x r) (D.x r)) ?_ f g
    intro p q
    rw [← Extract.rows,← box_eval]
    exact z _ _ _
  choose B hB using step
  have eq (u s v y : K) : Extract.val J u s v y = (s+y)*Extract.val B u s v y := by
    rw [Extract.rows,Extract.rows,at2,at2]
    simp only [mul_sum]
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    rw [← pad_eval (J f g),(hB f g).eval]
    ring
  refine ⟨B,?_,?_,slice_symm (m:=m) (n:=n) sy eq⟩
  · intro u s v y
    rw [box_eval,box_eval,eq]
  intro f g e h ne
  obtain ⟨⟨p,q,hp,hq,nz⟩,⟨r,t,hr,ht,nw⟩⟩ := (hB f g).reach ne
  obtain ⟨p',q',hp',hq',nz'⟩ := pad_hit nz
  obtain ⟨r',t',hr',ht',nw'⟩ := pad_hit nw
  have cp := c f g p' q' nz'
  have cr := c f g r' t' nw'
  omega

#print axioms divide
end
end Harborth.EvenStage.BundleAll.Vertical
