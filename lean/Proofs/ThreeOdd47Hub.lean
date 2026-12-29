import ThreeOdd47Grid

/-! Reduction to a single third-part vertex. Extend each cycle by zero.
All level matrices, including the terminal single, stay unchanged. -/
namespace Harborth.ThreeOdd47
open Finset Harborth.Upper Harborth.BasePaper Harborth.BasePaper.Pencil Harborth.Ribbon
open Harborth.Even47 (F)
noncomputable section
variable {l m n a h : ℕ} (v : Fin n)

def vertex : V l m 1 → V l m n := Sum.map id (Sum.map id (fun _ => v))
def embed : Edge l m 1 → Edge l m n
  | .inl x => .inl x
  | .inr (.inl (j,_)) => .inr (.inl (j,v))
  | .inr (.inr (_,i)) => .inr (.inr (v,i))

theorem vertex_inj : Function.Injective (vertex (l:=l) (m:=m) v) :=
  Function.Injective.sumMap Function.injective_id
    (Function.Injective.sumMap Function.injective_id (fun _ _ _ => Subsingleton.elim ..))

theorem embed_inj : Function.Injective (embed (l:=l) (m:=m) v) := by
  rintro (⟨i,j⟩ | (⟨j,t⟩ | ⟨t,i⟩)) (⟨p,q⟩ | (⟨q,u⟩ | ⟨u,p⟩)) <;>
    simp [embed,Subsingleton.elim (α:=Fin 1) _ 0]

theorem embed_ends (e : Edge l m 1) : ends (embed v e) =
    (vertex v (PL.first e),vertex v (PL.lastV e)) := by
  rcases e with ⟨i,j⟩ | (⟨j,t⟩ | ⟨t,i⟩) <;> rfl

theorem separate (e f : Edge l m 1) :
    Separate (embed v e) (embed v f) ↔ Separate e f := by
  simp only [Separate,embed_ends,(vertex_inj v).eq_iff,PL.first,PL.lastV,ne_eq]

def extend (x : Edge l m 1 → F) (e : Edge l m n) := ∑ g, if embed v g = e then x g else 0

theorem extend_sum (x : Edge l m 1 → F) (f : Edge l m n → F) :
    ∑ e, extend v x e * f e = ∑ g, x g * f (embed v g) := by
  simp only [extend,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem extend_cycle (x : Edge l m 1 → F) (hx : cycle PL.first PL.lastV x) :
    cycle PL.first PL.lastV (extend v x) := by
  intro w
  have eq (s : Edge l m n → V l m n) :
      ∑ e, (if s e = w then extend v x e else 0) =
      ∑ g, (if s (embed v g) = w then x g else 0) := by
    simpa only [mul_ite,mul_one,mul_zero] using extend_sum v x (fun e => if s e = w then 1 else 0)
  rw [eq,eq]
  by_cases hm : ∃ u, vertex (l:=l) (m:=m) v u = w
  · obtain ⟨u,rfl⟩ := hm
    simpa only [PL.first,PL.lastV,embed_ends,(vertex_inj v).eq_iff] using hx u
  push Not at hm
  simp only [PL.first,PL.lastV,embed_ends,if_neg (hm _),sum_const_zero,zero_add]

def hub (B : Strip.B1 F l m n) : Strip.B1 F l m 1 where
  bit e f := B.bit (embed v e) (embed v f)
  diag _ := B.diag _
  adj e f ne ns := B.adj _ _ ((embed_inj v).ne ne) (mt (separate v e f).mp ns)
  disjoint e f sep := B.disjoint _ _ ((separate v e f).mpr sep)
  products := by
    intro x y hx hy
    have p := B.products _ _ (extend_cycle v x hx) (extend_cycle v y hy)
    simp only [mul_assoc,← mul_sum,extend_sum] at p
    simpa only [mul_assoc,← mul_sum] using p

variable (B : B1 a h n)

theorem test_hub (l m L M : ℕ) : test (hub v B) 0 l m L M = test B v l m L M := by
  have z (p : O a) (q : O h) (t : T a h) : mask (hub v B) 0 p q t = mask B v p q t := by
    cases t <;> rfl
  simp only [test,z]

theorem price_hub : price (hub v B) 0 = price B v := by
  have e : test (hub v B) 0 = test B v := by funext l m L M; exact test_hub v B l m L M
  have a1 (j : ℕ) : QA (hub v B) 0 j = QA B v j := by rw [QA,e,QA]
  have b1 (j : ℕ) : QB (hub v B) 0 j = QB B v j := by rw [QB,e,QB]
  have a2 (j : ℕ) : qA (hub v B) 0 j = qA B v j := by unfold qA; rw [a1]
  have b2 (j : ℕ) : qB (hub v B) 0 j = qB B v j := by unfold qB; rw [b1]
  simp only [price,r,b0,a2,b2]

theorem single (s : ∀ {a h}, 2 ≤ a → 2 ≤ h → ∀ B : B1 a h 1, price B 0 ≤ excess B) :
    SPo := by
  intro a h n ha hh B v
  rw [← price_hub v B]
  exact s ha hh (hub v B)

#print axioms single
end
end Harborth.ThreeOdd47
