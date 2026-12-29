import ThreeOdd47DeficitScalar
namespace Harborth.ThreeOdd47.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}
variable {i u w j k : ℕ} {f : Poly a b}

def extra (G : B1 a b 1) (S : System a b) (j u w : ℕ) (f : Poly a b) :=
  M G (xi * e S j * (L u w * cut f))

theorem split_A (h : Data G S i u w) (hj : j+1+k=2*i)
    (hf : f ∈ span a b (shapeA a b k)) :
    F G S (j+1) (L u w * (X 1 * f)) = left G S i u w (j+1) k f +
      right G S i u w j k f + extra G S j u w f := by
  induction hf using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨x,y,s,t,hf,rfl⟩ := hm
    unfold shapeA at hf
    rw [extra,cut,onMono_apply,if_neg (by omega),mul_zero,mul_zero,map_zero,add_zero,
      right,mark_mono,if_neg (by omega),add_zero,left,mark_mono,
      show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],mono_mul,
      scalar h hj (by omega) (by omega) (by omega) (by omega) (by omega),
      show 1+y+(0+t)+2*w=y+t+2*w+1 by omega,zero_add,zero_add]
  | zero => simp [F,extra]
  | add f g _ _ r s =>
    simp only [F,extra,map_add,mul_add] at *
    rw [r,s]; abel
  | smul c f _ r =>
    simp only [F,extra,map_smul,mul_smul_comm,← smul_add] at *
    rw [r]

theorem pull (G : B1 a b 1) (S : System a b) (j : ℕ) (f : Poly a b) :
    F G S (j+1) (v*f) = F G S j f + M G (xi * e S j * f) := by
  rw [F,F,recurs S j,mul_add,add_mul,map_add,add_comm _ (M G _),← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]
  apply congrArg (M G)
  ring

theorem split_B (h : Data G S i u w) (hj : j+1+k=2*i)
    (hf : f ∈ span a b (shapeB a b k)) :
    F G S (j+1) (L u w * (X 3 * f)) = left G S i u w (j+1) k f +
      right G S i u w j k f + extra G S j u w f := by
  induction hf using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨x,y,s,t,hf,rfl⟩ := hm
    unfold shapeB at hf
    have ha := h.ha
    rw [left,mark_mono,if_neg (by omega),zero_add,right,mark_mono,extra,cut,onMono_apply]
    by_cases e : s=a
    · rw [if_pos e,show L u w * (X 3 * mono x y s t : Poly a b) =
        v * (L u w * mono x y (s-1) t) by
          have eq : (X 2 : Poly a b)^s = X 2 * X 2 ^ (s-1) := by
            rw [← pow_succ',Nat.sub_add_cancel (by omega)]
          unfold v mono; rw [eq]; ring,
        pull,scalar h (k:=k+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        show x+(k+1)=x+k+1 by omega,show s-1+1=s by omega]
    · rw [if_neg e,if_neg (by omega),mul_zero,mul_zero,map_zero,add_zero,
        show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono],mono_mul,
        scalar h hj (by omega) (by omega) (by omega) (by omega) (by omega),if_neg (by omega)]
  | zero => simp [F,extra]
  | add f g _ _ r s =>
    simp only [F,extra,map_add,mul_add] at *
    rw [r,s]; abel
  | smul c f _ r =>
    simp only [F,extra,map_smul,mul_smul_comm,← smul_add] at *
    rw [r]

#print axioms split_A
#print axioms split_B
end
end Harborth.ThreeOdd47.Slot.Transfer.Deficit
