import ThreeOdd47TransferProject
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial Transfer
noncomputable section
variable {a b : ℕ}

def pick : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if x<s ∨ (x=s ∧ y<t) then mono x y s t else 0

def unfix : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y _ _ => mono (x/2) (y/2) (x/2) (y/2)

def residualPart (f : Poly a b) := f + pick f + rev (pick (rev f))
theorem residual_mono (f : Poly a b) :
    unfix (diag (residualPart f)) = residualPart f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [residualPart,pick,rev_mono,onMono_apply]
    split
    next h =>
      rw [CharTwo.add_self_eq_zero,if_neg (by omega)]
      simp [diag,rev]
    next h =>
      split
      next h' => simp [rev_mono,CharTwo.add_self_eq_zero,diag]
      next h' =>
        have hs : x=s := by omega
        have ht : y=t := by omega
        subst s t
        simp only [show rev (0 : Poly a b) = 0 by simp [rev],add_zero]
        have e : diag (mono x y x y : Poly a b) = mono (x+x) (y+y) 0 0 := by
          simp [diag,mono,rename_X,pow_add]; ring
        rw [e,unfix,onMono_apply,show (x+x)/2=x by omega,show (y+y)/2=y by omega]
  | z => simp [residualPart,diag,rev]
  | add f g i j =>
    have h : residualPart (f+g) = residualPart f + residualPart g := by
      simp only [residualPart,rev,map_add]; ac_rfl
    rw [h,show ∀ f g : Poly a b, diag (f+g) = diag f + diag g from
      fun _ _ => map_add (rename ![0,1,0,1]) _ _,map_add,i,j]
  | scale c f i =>
    simp only [residualPart,rev,diag,map_smul,← smul_add] at *
    rw [i]

theorem diag_rev (f : Poly a b) : diag (rev f) = diag f := by
  unfold diag rev
  rw [rename_rename]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem half_central {f : Poly a b} (h : f ∈ central a b) (s : rev f = f) (d : diag f = 0) :
    ∃ g ∈ central a b, f = g + rev g := by
  have u := residual_mono f
  unfold residualPart at u
  rw [s,show ∀ f g : Poly a b, diag (f+g) = diag f + diag g from
    fun _ _ => map_add (rename ![0,1,0,1]) _ _,diag_rev,
    show diag (f+pick f) = diag f + diag (pick f) from map_add (rename ![0,1,0,1]) _ _,
    d,zero_add,CharTwo.add_self_eq_zero,map_zero,add_assoc] at u
  refine ⟨pick f,?_,CharTwo.add_eq_zero.mp u.symm⟩
  apply span_map pick h
  intro x y s t m
  rw [pick,onMono_apply]
  split
  · exact mono_mem m
  exact Submodule.zero_mem _
#print axioms half_central
end
end Harborth.ThreeOdd47.Slot
