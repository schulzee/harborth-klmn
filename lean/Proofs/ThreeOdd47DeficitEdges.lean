import ThreeOdd47DeficitCut
import ThreeOdd47TransferShadow
namespace Harborth.ThreeOdd47.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} (G : B1 a b 1) (S : System a b)
variable {i u w j k : ℕ} {f : Poly a b}

def left (i u w j k : ℕ) := mark (a:=a) (b:=b) fun x s n =>
  if u+1=i ∧ x+k=a ∧ s+1=a then phi G S (cap a b j (n+2*w+1)) else 0

def right (i u w j k : ℕ) := mark (a:=a) (b:=b) fun x s n =>
  if u+1=i ∧ x+k+1=a ∧ s=a then phi G S (cap a b j (n+2*w)) else 0

theorem left_v (H : Lift G S ∨ Central G S) :
    left G S i u w j k (v * S.r (k+1)) = 0 := by
  have h := r_mem H (k+1)
  generalize S.r (k+1) = p at h ⊢
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨x,y,s,t,h,rfl⟩ := hm
    rw [left,show (v : Poly a b) = mono 0 0 1 1 by simp [mono,v],mono_mul,mark_mono]
    unfold shape at h
    rw [if_neg (by omega)]
  | zero => simp
  | add _ _ _ _ g h => rw [mul_add,map_add,g,h,zero_add]
  | smul c _ _ g => rw [mul_smul_comm,map_smul,g,smul_zero]

theorem left_e (H : Lift G S ∨ Central G S) :
    left G S i u w j k (e S k) = left G S i u w j k (S.r k) := by
  rw [recurs S k,map_add,left_v G S H,add_zero]

theorem right_v :
    right G S i u w j k (v * f) = left G S i u w j (k+1) f := by
  induction f using by_mono with
  | h x y s t =>
    rw [right,left,show (v : Poly a b) = mono 0 0 1 1 by simp [mono,v],mono_mul,
      mark_mono,mark_mono]
    rw [show 0+x+k+1=x+(k+1) by omega,show 1+s=s+1 by omega,
      show 0+y+(1+t)+2*w=y+t+2*w+1 by omega]
  | z => simp
  | add _ _ h g => rw [mul_add,map_add,h,g,map_add]
  | scale c _ h => rw [mul_smul_comm,map_smul,h,map_smul]

theorem right_zero (ha : 2 ≤ a) (H : Lift G S ∨ Central G S) (hy : eta ∣ S.J) :
    right G S i u w j k (S.r k) = 0 := by
  unfold right
  rw [← mark_py]
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ (py_mem H hy ha k)
  rintro _ ⟨x,y,s,t,h,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [mark_mono,if_neg (by omega)]

theorem right_e (ha : 2 ≤ a) (H : Lift G S ∨ Central G S) (hy : eta ∣ S.J) :
    right G S i u w j k (e S k) = left G S i u w j (k+1) (S.r (k+1)) := by
  have h := right_zero (i:=i) (u:=u) (w:=w) (j:=j) (k:=k) G S ha H hy
  rw [recurs S k,map_add,right_v,CharTwo.add_eq_zero] at h
  exact h

theorem left_zero (H : Lift G S ∨ Central G S) :
    left G S i u w j 0 (S.r 0) = 0 := by
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ (r_mem H 0)
  rintro _ ⟨x,y,s,t,h,rfl⟩
  unfold shape at h
  apply LinearMap.mem_ker.mpr
  rw [left,mark_mono,if_neg (by omega)]

#print axioms left_e
#print axioms right_e
#print axioms left_zero
end
end Harborth.ThreeOdd47.Slot.Transfer.Deficit
