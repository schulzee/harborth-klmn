import ThreeOdd47DeficitEdges
namespace Harborth.ThreeOdd47.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}
variable {i u w j k : ℕ} {f : Poly a b}
set_option maxHeartbeats 500000

structure Data (G : B1 a b 1) (S : System a b) (i u w : ℕ) : Prop where
  ha : 2 ≤ a
  hb : 2 ≤ b
  H : Lift G S ∨ Central G S
  kill : ∀ q, high a b i u w q → phi G S q = 0
  hu : u < i
  hw : w < i
  pos : 0 < w

theorem scalar (h : Data G S i u w) (hj : j+k=2*i)
    {x y s t : ℕ} (hx : x+k ≤ a) (hy : y+k ≤ b) (hs : s<a) (ht : t≤b)
    (hn : k < 2 → k+y+t ≥ 1) :
    F G S j (L u w * mono x y s t) =
      if u+1=i ∧ x+k=a ∧ s+1=a then
        phi G S (cap a b j (y+t+2*w)) else 0 := by
  obtain ⟨ha,hb,H,kill,hu,hw,pos⟩ := h
  rw [L,mono_mul,zero_add,zero_add]
  change phi G S ⟨j,2*u+x,2*w+y,s,t⟩ = _
  rw [collapse_value hb H kill (j:=0) (by omega) (by omega) (by unfold box; omega)
    (by omega) (by omega) (by intro he; omega)]
  split
  next h =>
    rw [if_pos (by omega),collapse,show a-1-s=0 by omega,add_zero,add_zero,
      show 2*w+y+t=y+t+2*w by omega]
  rw [if_neg (by omega)]

#print axioms scalar
end
end Harborth.ThreeOdd47.Slot.Transfer.Deficit
