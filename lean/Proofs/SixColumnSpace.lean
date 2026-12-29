import SixColumnCoefficients
import SixColumnResidual
namespace Harborth.SixColumn
open Harborth.EvenStage Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {n a : ℕ}
variable (D : Data K n 6)

def nodes : Nodes K n where
  s := D.x
  u := D.u
  b := wt D.u
  c := wt D.x
  hs := D.hx
  hu := D.hu
  hb := lagrangeWeight_ne_zero D.hu
  hc := lagrangeWeight_ne_zero D.hx

def bits : Grid n K := fun r t i j => if D.bit r i t j then 1 else 0
def paths : Grid n K := fun r t i j => D.lift r i t j

variable [CharP K 2]

lemma span_half (J : Coeff K a 3 2) : ∃ Q, Span (nodes D) (Half a) Q ∧
    grid (nodes D) J = Q + flip Q := by
  let m := fun x : Six a => mon (nodes D) (J x) x.val.1.1.val x.val.2.1.val
    x.val.1.2.val x.val.2.2.val
  refine ⟨∑ x, m x,?_,?_⟩
  · suffices ∀ S : Finset (Six a), Span (nodes D) (Half a) (∑ x ∈ S, m x) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | @insert x S hx ih =>
      rw [Finset.sum_insert hx]
      refine .add (.atom _ _ _ _ _ ?_) ih
      have e := x.property
      simp only [orig,caps] at e
      unfold Half Support
      omega
  · funext r t i j
    simp only [grid,EvenStage.eval,alt,term,Pi.add_apply,flip,Finset.sum_apply,m,mon,
      ← Finset.sum_add_distrib,CharTwo.sub_eq_add]
    exact Finset.sum_congr rfl fun x _ => by ring

lemma path_key {J : Coeff K a 3 2} (h : D.Keys 1 J) :
    Key a (nodes D) (paths D) (grid (nodes D) J) := by
  intro b p q k l hb hp hq hk hl
  refine Eq.trans ?_ (h b hb p q k l (by omega) (by omega) (by omega) (by omega))
  simp only [test,total,raise,shift,grid,paths,nodes,wt,Data.key,EvenStage.moment,
    Data.strip,Finset.mul_sum,CharTwo.sub_eq_add]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [CharP K 2] in
lemma path_parts (L : Pairing K n 6) (hp : Path L)
    (lifted : D.lift = lift (perm (bits D)) L) :
    ∃ H V, Hor H ∧ Vert V ∧ paths D = H + V := by
  obtain ⟨s,u,h⟩ := hp.1
  refine ⟨fun r t _ j => ∑ x, ∑ y, s r x y * bits D x t y j,
    fun _ t i j => ∑ x, ∑ y, u i x y * bits D x t y j,fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,?_⟩
  funext r t i j
  simp only [paths,lifted,lift,perm,h,add_mul,Finset.sum_add_distrib,Pi.add_apply]

structure B1 : Prop where
  symm : ∀ r t i j, bits D r t i j + bits D t r j i =
    (if r=t then 1 else 0) + (if i=j then 1 else 0)
  ortho : orthogonal (perm (bits D))

theorem space_zero (hn : n=2*a+1) (ha : 4 ≤ a)
    (ind : independent (nodes D)) (b1 : B1 D)
    (L : Pairing K n 6) (hp : Path L) (bin : ∀ r i t j, L r i t j ^ 2 = L r i t j)
    (lifted : D.lift = lift (perm (bits D)) L) :
    D.space a 3 2 1 = ⊥ := by
  have bc : Binary (bits D) := by
    intro r t i j; unfold bits; split <;> simp
  have bp : Binary (paths D) := by
    intro r t i j
    simp only [paths,lifted,lift,perm,CharTwo.sum_sq,mul_pow,bin,bc _ _ _ _]
  have tour (i) : Tour (slice (bits D) i i) := by
    refine ⟨fun r t => bc r t i i,fun r t ne => ?_⟩
    simpa [ne,slice] using b1.symm r t i i
  obtain ⟨H,V,hh,hv,e⟩ := path_parts D L hp lifted
  have co := compatible (P := paths D) b1.ortho (sym_cyclic b1.symm) hp lifted
  apply bot_unique
  rintro J ⟨cross,keys⟩
  obtain ⟨Q,hq,eq⟩ := span_half D J
  apply grid_inj (nodes D) hn ha
  refine six_column hn ha ⟨rfl,rfl⟩ ind bc tour bp hh hv e (co.split _)
    (co.rem ⟨0,by omega⟩ e hv) hq eq ?_ (path_key D keys)
  intro r t i j ij rt ne
  exact cross _ _ _ _ rt ij (by by_contra h; exact ne (by simp [bits,h]))

#print axioms space_zero
end
end Harborth.SixColumn
