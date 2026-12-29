import SplitAllExchange

/-! Card 129 §5.2. Orient one term from each pair at stage zero, then
propagate the half test using the extra endpoint of the row trace. -/
namespace Harborth.EvenStage.BundleAll.Vertical
open Harborth.PoleCoefficients OrderOne.Shift Finset
open OddTwo (SimpleCap spanCap prod_span functional_eq trace_of_half)
noncomputable section
variable {K : Type} [Field K] {m d n w L i : ℕ} {D : Data K (2*m+1) (2*d)}
    {J B : Array4 K n w}
set_option maxHeartbeats 1600000
lemma half_of_keys (alt : OrderOne.Shift.Alt4 J)
    (cap : ∀ i j k l, J i j k l ≠ 0 → SimpleCap m d i.val j.val k.val l.val)
    (keys : ∀ i j k l, J i j k l ≠ 0 →
      functional D (value J) (mono i.val k.val j.val l.val) = 0 ∨
      functional D (value J) (mono j.val l.val i.val k.val) = 0) :
    ∃ N, Half (value J) N ∧ value J*N ∈ Product m d ∧
      D.quad D.lift (PoleCoefficients.halfKey (value J) N) = 0 := by
  let M := spanCap (K:=K) m d ⊓ LinearMap.ker (functional D (value J))
  let S := LinearMap.id (R:=K) (M:=Func K) + EvenStage.flip
  have mem (i j k l) (h : J i j k l ≠ 0) :
      (mono i.val k.val j.val l.val : Func K) ∈ spanCap m d :=
    Submodule.subset_span ⟨_,_,_,_,cap i j k l h,rfl⟩
  have e : value J ∈ spanCap m d :=
    pairs_of_alt alt _ fun i j k l h => Submodule.add_mem _ (mem i j k l h)
      (mem j i l k (by rwa [alt.1 j i l k]))
  have g : value J ∈ M.map S := by
    apply pairs_of_alt alt
    intro i j k l h
    rcases keys i j k l h with x|x
    · refine ⟨mono i.val k.val j.val l.val,⟨mem i j k l h,x⟩,?_⟩
      funext u s v y
      change mono i.val k.val j.val l.val u s v y + mono i.val k.val j.val l.val v y u s = _
      simp only [Pi.add_apply,mono]; ring
    · refine ⟨mono j.val l.val i.val k.val,⟨mem j i l k (by rwa [alt.1 j i l k]),x⟩,?_⟩
      funext u s v y
      change mono j.val l.val i.val k.val u s v y + mono j.val l.val i.val k.val v y u s = _
      simp only [Pi.add_apply,mono]; ring
  obtain ⟨N,⟨hn,hz⟩,he⟩ := g
  refine ⟨N,?_,prod_span e hn,hz⟩
  intro u s v y; rw [← he]; rfl


def OneHalf (D : Data K (2*m+1) (2*d)) (B : Array4 K n w) :=
  ∀ f g e h, B f g e h ≠ 0 →
    functional D (value B) (mono f.val e.val g.val h.val) = 0 ∨
    functional D (value B) (mono g.val h.val f.val e.val) = 0

variable [CharP K 2] (D : Data K (2*m+1) (2*d)) (r : Fin (2*m+1)) (t : Fin (2*d))

lemma start (alt : Alt4 J) (cap : EndCols m d L J) (cond : Conditions D r t L (value J)) :
    Cap m d 0 J ∧ OneHalf (D.along (root r t)) J := by
  have lim (f g e h) (nz : J f g e h ≠ 0) :
      f.val < d ∧ g.val < d ∧ e.val+1 ≤ m+L ∧ h.val+1 ≤ m+L ∧
      e.val+h.val+2 ≤ 2*m ∧ f.val+h.val+3 ≤ m+d ∧ e.val+g.val+3 ≤ m+d := by
    have b := cap.1 e h f g nz
    unfold caps at b
    have := cap.2 f g e h nz
    have := cap.2 g f h e (by rwa [alt.1 g f h e])
    omega
  constructor
  · intro f g e h nz; have := lim f g e h nz;omega
  intro f g e h nz
  have b := lim f g e h nz
  rw [functional_eq,functional_eq]
  have tests (c p q k l : ℕ) (hc : c ≤ L) (hp : p+c < d) (hq : q < d+c)
      (hk : k+c ≤ m) (hl : l ≤ m+c) :
      (D.along (root r t)).quad (D.along (root r t)).lift
        (fun u s v y => (u+v)*(s+y)*value J u s v y*u^p*v^q*s^k*y^l) = 0 := by
    have z := cond.2 c hc p q k l hp hq hk hl
    rw [Eight.Odd.keySum_quad] at z
    exact z
  rcases le_total e.val h.val with he|he
  · exact Or.inl (tests (h.val-m) _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  exact Or.inr (tests (e.val-m) _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))

lemma next_half (D : Data K (2*m+1) (2*d)) (cp : Cap m d (i+1) B) (dv : Div J B)
    (lo : Small D J) (sq : Square D J) : OneHalf D B := by
  intro f g e h ne
  have b := cp f g e h ne
  rw [functional_eq,functional_eq]
  have eq (p q k l : ℕ) : D.quad D.lift
      (fun u s v y => (u+v)*(s+y)*value B u s v y*u^p*v^q*s^k*y^l) = E D J p q k l := by
    unfold E
    congr 1
    funext u s v y
    rw [dv u s v y]
    ring
  rw [eq,eq]
  by_cases first : f.val+2 ≤ d ∧ e.val ≤ m
  · exact Or.inl (lo _ _ _ _ first.1 b.2.1 first.2 (by omega))
  by_cases second : g.val+2 ≤ d ∧ h.val ≤ m
  · exact Or.inr (lo _ _ _ _ second.1 b.1 second.2 (by omega))
  left
  rw [show g.val = f.val by omega]
  exact sq _ _ _ b.1 (by omega) (by omega)

lemma trace_row (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (ind : D.JointIndependent)
    (cp : Cap m d i B) (alt : Alt4 B) (cr : ZeroCross D (value B))
    (one : OneHalf (D.along (root r t)) B) :
    (D.along (root r t)).RowTrace (a:=m) adj (value B) := by
  have supp (f g e h) (ne : B f g e h ≠ 0) : SimpleCap m d f.val g.val e.val h.val := by
    have b := cp _ _ _ _ ne
    unfold SimpleCap
    omega
  obtain ⟨N,h,prod,zero⟩ := half_of_keys (D:=D.along (root r t)) alt supp one
  exact trace_of_half (D.along (root r t)) ind ho adj (path_root r t) rfl (D.root_binary r t) h prod cr zero

#print axioms start
#print axioms next_half
#print axioms trace_row
end
end Harborth.EvenStage.BundleAll.Vertical
