import ThreeOdd47TransferShadow

/-! R96 §§9.2–9.3. Reflected products as restricted functionals. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

theorem shadow_at (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (kill : ∀ q, high a b i u w q → phi G S q = 0)
    {l c d e f x y s t j : ℕ} (hs : x+e+j<a) (ht : y+f+j≤b)
    (k : box a b (l+j) (s+c) (t+d) (x+e+j) (y+f+j))
    (hd : s+c+x+e+2*i+1 ≤ 2*a+l+2*u)
    (hn : 2*w ≤ t+d+y+f+j)
    (hn' : w+1=i → l ≤ t+d+y+f ∨ (l=t+d+y+f+1 ∧ 2*i ≤ l+j+1)) :
    phi G S ⟨l,s+c,t+d,x+e,y+f⟩ = shadow G S l c d e f x s (y+t) := by
  rw [collapse_value hb H kill hs ht k (by omega) (by omega) (by intros; specialize hn' ‹_›; omega)]
  unfold shadow collapse
  rw [← add_assoc (s+c) x e,show t+d+(y+f)=y+t+d+f by omega]

theorem left_box {a b i u w x y s t : ℕ}
    (hi : 2 ≤ i) (hu : u < i) (hw : w < i)
    (k : grade a b 0 x y s t) :
    ∃ j, x+j < a ∧ y+j ≤ b ∧ box a b (2*i+j) (s+2*u) (t+2*w) (x+j) (y+j) := by
  obtain ⟨_,_,_,_,_,j,hj⟩ := k
  by_cases lt : x+j < a
  · exact ⟨j,lt,by omega,by unfold box; omega⟩
  · exact ⟨j-1,by omega,by omega,by unfold box; omega⟩

theorem left_shadow (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hi : 2 ≤ i) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    F G S (2*i) (L u w * rev (W S 0)) =
      mark (shadow G S (2*i) (2*u) (2*w) 0 0) (W S 0) := by
  refine reflect_mark _ _ _ _ _ _ ?_ (W_mem H 0)
  intro x y s t k
  obtain ⟨j,hs,ht,q⟩ := left_box hi hu hw k
  obtain ⟨_,_,_,_,_,z,hz⟩ := k
  exact shadow_at (j:=j) hb H kill hs ht q (by omega) (by omega) (by intros; omega)

theorem right_shadow (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hi : 2 ≤ i) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    F G S 0 (rev (L u w) * rev (W S (2*i))) =
      mark (shadow G S 0 0 0 (2*u) (2*w)) (W S (2*i)) := by
  rw [L,rev_mono]
  refine reflect_mark _ _ _ _ _ _ ?_ (W_mem H _)
  rintro x y s t ⟨_,_,_,_,_,j,hj⟩
  apply shadow_at (j:=j+1) hb H kill
  · omega
  · omega
  · unfold box; omega
  · omega
  · omega
  · intros; omega

theorem left_zero (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hd : eta ∣ S.J) (hi : 2 ≤ i) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    F G S (2*i) (L u w * rev (W S 0)) = 0 := by
  rw [left_shadow hb H hi hu hw kill,mark_W]
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ (py_mem H hd ha 0)
  rintro _ ⟨x,y,s,t,k,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [mark_mono,shadow,if_neg (by omega)]

#print axioms left_zero
#print axioms right_shadow

end
end Harborth.ThreeOdd47.Slot.Transfer
