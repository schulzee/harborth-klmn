import Even47KeysBasis
import Even47Alternating
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support Limits
noncomputable section
variable {a d : ℕ} {D : B1 a d}

abbrev Band (a d : ℕ) (c : Level a d) :=
  (Fin (d-(c.val+4)) × Fin (a-4) × Fin (a-(c.val+4))) ⊕
  (Fin (a-(c.val+4)) × Fin (d-4) × Fin (d-(c.val+4)))
abbrev Bands (a d : ℕ) := Σ c : Level a d, Band a d c
abbrev Index (a d : ℕ) := Base a d ⊕ Bands a d ⊕ Bands a d

def bandPow : Bands a d → Powers
  | ⟨c,.inl (m,b,h)⟩ => ⟨d-1+c.val,b.val,m.val,h.val⟩
  | ⟨c,.inr (h,b,m)⟩ => ⟨b.val,a-1+c.val,m.val,h.val⟩

def idxPow : Index a d → Powers
  | .inl z => ⟨z.1.2.val,z.1.1.val,z.2.2.val,z.2.1.val⟩
  | .inr (.inl b) => bandPow b
  | .inr (.inr b) => (bandPow b).flip

def tag : Index a d → Piece
  | .inl _ => .box
  | .inr (.inl ⟨c,.inl _⟩) => .colL c.val
  | .inr (.inl ⟨c,.inr _⟩) => .rowL c.val
  | .inr (.inr ⟨c,.inl _⟩) => .colR c.val
  | .inr (.inr ⟨c,.inr _⟩) => .rowR c.val

theorem tagged (i : Index a d) : allowed a d (idxPow i).u (idxPow i).s
    (idxPow i).v (idxPow i).y (tag i) := by
  rcases i with z | (⟨c,x|x⟩|⟨c,x|x⟩)
  · simp only [idxPow,tag,allowed]; omega
  all_goals
    have t := mem_Icc.mp c.property
    rcases x with ⟨m,b,h⟩
    simp only [tag,idxPow,bandPow,Powers.flip,allowed]
    omega

theorem idx_inj : Function.Injective (idxPow (a:=a) (d:=d)) := by
  intro i j e
  have t := tagged i
  rw [e] at t
  have u := unique_piece t (tagged j)
  rcases i with z | (⟨c,x|x⟩|⟨c,x|x⟩) <;>
    rcases j with w | (⟨b,y|y⟩|⟨b,y|y⟩) <;> simp [tag] at u
  · simp [idxPow,Fin.ext_iff.symm] at e
    exact congrArg Sum.inl (Prod.ext (Prod.ext e.2.1 e.1) (Prod.ext e.2.2.2 e.2.2.1))
  all_goals
    subst b
    rcases x with ⟨m,t,h⟩
    rcases y with ⟨n,k,g⟩
    simp [idxPow,bandPow,Powers.flip,Fin.ext_iff.symm] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rfl
#print axioms idx_inj
end
end Harborth.Even47.Ordered
