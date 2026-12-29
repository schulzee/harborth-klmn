import Even47Half
import Even47Vertical
namespace Harborth.Even47.Support
variable {k : Type} [Field k] {a d i j u v s y : ℕ}

def stage (a d i u v : ℕ) (f : ℕ → ℕ → k) :=
  ∀ e h, (raiseRow^[i] f) e h ≠ 0 → ∃ t, allowed a d u e v h t

theorem stage.bounds {f : ℕ → ℕ → k} (hf : stage a d i u v f) (h : f s y ≠ 0) :
    u+v+3 ≤ 2*d ∧ s+y+3+i ≤ 2*a ∧ u+y+3+i ≤ a+d ∧ s+v+3+i ≤ a+d ∧
    u+2 ≤ d+min a d ∧ v+2 ≤ d+min a d ∧ s+2+i ≤ a+min a d ∧ y+2+i ≤ a+min a d := by
  obtain ⟨⟨e,b,w,he,eq⟩,⟨r,l,z,hl,er⟩⟩ := persist_degree f h i
  obtain ⟨t,ht⟩ := hf e b w
  obtain ⟨p,hp⟩ := hf r l z
  have one := Support.bounds ht
  have two := Support.bounds hp
  omega

/-- The two extrema may occur at different row monomials. The column
power identifies the same strip in both. -/
theorem stage.high {f : ℕ → ℕ → k} (hf : stage a d i u v f) (h : f s y ≠ 0)
    (hj : 0 < j) (hu : d ≤ u) :
    ∃ c, 1 ≤ c ∧ c < min a d ∧ u+1=d+c ∧ Compare.Window a d c i j s (y+1) v := by
  obtain ⟨⟨e,b,w,he,eq⟩,⟨r,l,z,hl,er⟩⟩ := persist_degree f h i
  obtain ⟨t,ht⟩ := hf e b w
  obtain ⟨p,hp⟩ := hf r l z
  obtain ⟨c,rfl,_,hc⟩ := (columns ht).2.2.1 (by omega)
  obtain ⟨c',rfl,_,hc'⟩ := (columns hp).2.2.1 (by omega)
  simp only [allowed] at ht hp
  exact ⟨c,by omega,by omega,hc,⟨hj,by omega,by omega,by omega⟩⟩

/-- An individual term in the Laurent expansion before cancellations.
u^U v^v gives u^p v^q via a shift b. -/
theorem stage.above {f : ℕ → ℕ → k} (hf : stage a d i u v f) (h : f s y ≠ 0)
    {b p q : ℕ} (hj : 0 < j) (shift : p+j+b=u) (target : q=v+b) (above : d < p) :
    ∃ c, 1 ≤ c ∧ c < min a d ∧ p=d+c-1-j-b ∧ b < c-j ∧ q < d ∧
      s < a ∧ y+1 < a ∧ Compare.Window a d c i j s (y+1) v := by
  obtain ⟨c,hc,cl,e,w⟩ := hf.high h hj (by omega)
  have hb := w.bCap
  have ha := w.aCap
  have hg := w.gCap
  exact ⟨c,hc,cl,by omega,by omega,by omega,by omega,by omega,w⟩

#print axioms stage.bounds
#print axioms stage.above
end Harborth.Even47.Support
