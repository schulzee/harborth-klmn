import ThreeOdd47TransferOrder
import ThreeOdd47FirstDefs

/-! R96 §9.1. Redistribution of the total y+t and advance to another tail. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b}
def phi (G : B1 a b 1) (S : System a b) (p : Index) :=
  M G (xi*S.r p.i * mono p.x p.y p.s p.t)

theorem zero_tail (T : Tail a b) (h : ∀ i, T.e i = 0) (i : ℕ) : T.r i = 0 := by
  obtain ⟨N,H⟩ := T.finite
  suffices ∀ j i, N ≤ i+j → T.r i = 0 from this N i (by omega)
  intro j
  induction j with
  | zero => exact fun i hi => H i (by omega)
  | succ j ih =>
    intro i hi
    rw [T.recurs i,h i,ih (i+1) (by omega),mul_zero,add_zero]

theorem basic (H : Lift G S ∨ Central G S) (i : ℕ) (h : f ∈ span a b (ordinary a b i)) :
    M G (wz * S.r i * f) = 0 := by
  unfold System.r
  rcases H with l|c
  · rw [mul_add,add_mul,map_add,l.vanA _ _ (span_mono (by
      unfold ordinary testA; intros; omega) h),l.vanB _ _ (span_mono (by
      unfold ordinary testB; intros; omega) h),add_zero]
  · rw [zero_tail S.B c.dimB i,add_zero,c.vanA _ _ h]

theorem adjacent (H : Lift G S ∨ Central G S) {i x y s t : ℕ}
    (h : ordinary a b i x y s t) :
    phi G S ⟨i,x,y+1,s,t⟩ = phi G S ⟨i,x,y,s,t+1⟩ := by
  apply CharTwo.add_eq_zero.mp
  unfold phi
  rw [← map_add]
  convert basic H i (mono_mem h) using 2
  simp only [mono,pow_succ,wz,xi]; ring

theorem relocate (H : Lift G S ∨ Central G S) {i x y s t u v : ℕ}
    (h : box a b i x y s t) (hu : u < b+i) (hv : v ≤ b) (he : y+t=u+v) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i,x,u,s,v⟩ := by
  have aux : ∀ d y t u v, box a b i x y s t → u < b+i → v ≤ b → y+t=u+v → y+d=u →
      phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i,x,u,s,v⟩ := by
    intro d; induction d with
    | zero => intro y t u v _ _ _ ht hy; rw [show y=u by omega,show t=v by omega]
    | succ d ih =>
      intro y t u v ht hu hv hn hy
      cases t with
      | zero => omega
      | succ t =>
        unfold box at ht
        exact (adjacent H (show ordinary a b i x y s t by unfold ordinary; omega)).symm.trans
          (ih (y+1) t u v (by unfold box; omega) hu hv (by omega) (by omega))
  rcases le_total y u with l|l
  · exact aux (u-y) y t u v h hu hv he (by omega)
  · unfold box at h
    exact (aux (y-u) u v y t (by unfold box; omega) (by omega) (by omega) he.symm (by omega)).symm

theorem advance (H : Lift G S ∨ Central G S) {i x y s t : ℕ}
    (h : box a b i x y s t) (hs : s+1 < a) (ht : t < b) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i+1,x,y,s+1,t+1⟩ := by
  have k : xi * e S i * mono x y s t ∈ span a b (fun _ _ s t => s < 2*a ∧ t < 2*b) := by
    have hx : (xi : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t = 0) := by
      rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
      exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
    have m : xi * e S i ∈ span a b (fun _ _ s t => s ≤ a+1 ∧ t ≤ b) :=
      span_mul hx (e_mem H i) (by intros; omega)
    exact span_mul m (mono_mem (P:=fun _ _ r w => r+1 < a ∧ w < b) ⟨hs,ht⟩) (by intros; omega)
  simp only [phi]
  rw [recurs S i,mul_add,add_mul,map_add,free_target G k,zero_add]
  congr 1
  simp only [mono,v,pow_succ]; ring

theorem next_test (hb : 2 ≤ b) (H : Lift G S ∨ Central G S) {p : Index} (hp : p.ok a b)
    (hs : p.s+1 < a) :
    ∃ q : Index, q.ok a b ∧ q.i = p.i+1 ∧ q.n = p.n+1 ∧ q.D a = p.D a ∧
      phi G S p = phi G S q := by
  obtain ⟨i,x,y,s,t⟩ := p
  simp only [ok,box] at hp
  simp only at hs
  let w := min t (b-1)
  let z := y+t-w
  refine ⟨⟨i+1,x,z,s+1,w+1⟩,?_,rfl,?_,?_,?_⟩
  · simp only [ok,box,z,w]; omega
  · simp only [n,z,w]; omega
  · simp only [D]; omega
  · exact (relocate H hp (u:=z) (v:=w) (by unfold z w; omega)
      (by unfold w; omega) (by unfold z w; omega)).trans
        (advance H (by unfold box z w; omega) hs (by unfold w; omega))

#print axioms next_test
end
end Harborth.ThreeOdd47.Slot.Transfer
