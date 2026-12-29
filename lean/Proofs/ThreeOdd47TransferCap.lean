import ThreeOdd47TransferGrade

/-! The deficit-one functional of R96 §9.3, with all available advances
already made. It depends only on the total y+t. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

def cap (a b l n : ℕ) : Index :=
  ⟨l,a+l-2,n-b,a-1,min n b⟩

theorem cap_value (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    {p : Index} (hp : p.ok a b) (hd : p.D a = 1) :
    phi G S p = phi G S (cap a b (p.i+(a-1-p.s)) (p.n+(a-1-p.s))) := by
  suffices ∀ j (p : Index), p.ok a b → p.D a = 1 → a-1-p.s = j →
      phi G S p = phi G S (cap a b (p.i+j) (p.n+j)) from this _ p hp hd rfl
  intro j
  induction j with
  | zero =>
    rintro ⟨l,x,y,s,t⟩ h d e
    simp only [Index.ok,box] at h
    simp only [Index.D] at d
    simp only [cap,Index.n,Nat.add_zero] at *
    rw [show a+l-2=x by omega,show a-1=s by omega]
    exact relocate H h (by omega) (by omega) (by omega)
  | succ j ih =>
    intro p k d e
    obtain ⟨l,x,y,s,t⟩ := p
    simp only [Index.ok,box] at k
    simp only [Index.D] at d
    simp only at e
    let z := min t (b-1)
    let r := y+t-z
    have m : box a b l x r s z := by unfold box r z; omega
    have eq := (relocate H k m.2.2.2.1 m.2.2.2.2.1 (by unfold r z; omega)).trans
      (advance H m (by omega) (by unfold z; omega))
    rw [eq,ih ⟨l+1,x,r,s+1,z+1⟩ (by simp only [Index.ok,box,r,z]; omega)
      (by simp only [Index.D]; omega) (by simp only; omega)]
    simp only [Index.n]
    congr 2 <;> (try unfold r z) <;> omega

theorem free_step (H : Lift G S ∨ Central G S) (l x y s t : ℕ)
    (hs : s+1<a) (ht : t<b) :
    phi G S ⟨l,x,y,s,t⟩ = phi G S ⟨l+1,x,y,s+1,t+1⟩ := by
  have m : xi * e S l ∈ span a b (fun _ _ s t => s ≤ a+1 ∧ t ≤ b) :=
    span_mul xi_mem (e_mem H l) (by intros; omega)
  have k : xi * e S l * mono x y s t ∈ span a b (fun _ _ s t => s < 2*a ∧ t < 2*b) :=
    span_mul m (mono_mem (P:=fun _ _ r w => r+1 < a ∧ w < b) ⟨hs,ht⟩) (by intros; omega)
  simp only [phi]
  rw [recurs S l,mul_add,add_mul,map_add,free_target G k,zero_add]
  congr 1
  simp only [mono,v,pow_succ]; ring

theorem many_steps (H : Lift G S ∨ Central G S) {l x y s t j : ℕ}
    (hs : s+j<a) (ht : t+j≤b) :
    phi G S ⟨l,x,y,s,t⟩ = phi G S ⟨l+j,x,y,s+j,t+j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (ih (by omega) (by omega)).trans
      (free_step H _ _ _ _ _ (by omega) (by omega))

def collapse (a b l x y s t : ℕ) := cap a b (l+(a-1-s)) (y+t+(a-1-s))

theorem collapse_value (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (kill : ∀ q, high a b i u w q → phi G S q = 0)
    {l x y s t j : ℕ} (hs : s+j<a) (ht : t+j≤b)
    (k : box a b (l+j) x y (s+j) (t+j))
    (d : x+s+2*i+1 ≤ 2*a+l+2*u)
    (hn : 2*w ≤ y+t+j)
    (hn' : w+1=i → l ≤ y+t ∨ (l=y+t+1 ∧ 2*i ≤ l+j+1)) :
    phi G S ⟨l,x,y,s,t⟩ =
      if x+s+3 = 2*a+l then phi G S (collapse a b l x y s t) else 0 := by
  rw [many_steps H hs ht]
  split
  · rw [cap_value (p:=⟨l+j,x,y,s+j,t+j⟩) hb H k (by simp only [Index.D]; omega)]
    simp only [collapse,Index.n]
    congr 2 <;> omega
  · apply kill
    refine ⟨k,?_,?_,?_,?_⟩
    · simp only [Index.D]; unfold box at k; omega
    · simp only [Index.D]; omega
    · simp only [Index.n]; omega
    · intro he
      specialize hn' he
      simp only [Index.n]; omega

#print axioms collapse_value
end
end Harborth.ThreeOdd47.Slot.Transfer
