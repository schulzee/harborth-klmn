import ThreeOdd47Recover
import ThreeOdd47Deriv
open Harborth.TwoEven47 (recover)
namespace Harborth.ThreeOdd47.Slot
open Finset MvPolynomial
noncomputable section
variable {a b : ℕ} {f : Poly a b}

def onGrid (a b : ℕ) := span a b (fun i j k l => i+k ≤ 2*a ∧ j+l ≤ 2*b)

theorem diag_repr (h : f ∈ onGrid a b) : ∃ c : O a → O b → K a b,
    diag f = ∑ i, ∑ j, c i j • mono i.val j.val 0 0 := by
  unfold onGrid at h
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,k,l,⟨hi,hj⟩,rfl⟩ := e
    let p : O a := ⟨i+k,by omega⟩
    let q : O b := ⟨j+l,by omega⟩
    refine ⟨fun x y => if p=x then if q=y then 1 else 0 else 0,?_⟩
    simp [diag,mono,rename_X,ite_smul,p,q,pow_add]
    ring
  | zero => exact ⟨0,by simp [diag]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    refine ⟨c+d,?_⟩
    simp only [diag,map_add] at *
    rw [hc,hd]
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
  | smul s _ _ ha =>
    obtain ⟨c,hc⟩ := ha
    refine ⟨s • c,?_⟩
    simp only [diag,map_smul] at *
    rw [hc]
    simp [smul_sum,mul_smul]

theorem diag_pair (p q : Grid a b) (f : Poly a b) :
    atPair p q (diag f) = atPair p p f := by
  simp only [atPair,AlgHom.toLinearMap_apply,diag,aeval_rename]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem diag_of_grid (hf : f ∈ onGrid a b) (hz : ∀ p, atPair p p f = 0) : diag f = 0 := by
  obtain ⟨c,hc⟩ := diag_repr hf
  have g (p : O a) (q : O b) : ∑ i : O a, (∑ j : O b, c i j * y q^j.val) * x p ^ i.val = 0 := by
    rw [← hz (p,q),← diag_pair _ (p,q),hc]
    simp only [map_sum,map_smul,smul_eq_mul,at_mono,sum_mul,pow_zero,mul_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have cx (q : O b) := recover (xin (a:=a) (h:=b)) (m:=2*a+1) (by simp [O])
    (fun i => ∑ j : O b, c i j * y q ^ j.val) (fun p => g p q)
  have cy (i : O a) : c i = 0 := recover (yin (a:=a) (h:=b)) (by simp [O]) (c i)
    (fun q => congrFun (cx q) i)
  simp [hc,cy]

#print axioms diag_of_grid
end
end Harborth.ThreeOdd47.Slot
