import TwoOdd47PairedScale
namespace Harborth.TwoOdd47.Paired
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.ThreeOdd47.Slot.Lim
open Harborth.Even47 (weight F)
open Harborth.Even47.Limits Harborth.EvenStage.OrderOne.Shift

section
variable {I J : Type} [Fintype I] [Fintype J]

def pencil (u v : K a b) := emb a b v + t a b * (emb a b u - emb a b v)

lemma transfer {A B : Matrix I J (K a b)}
    (r : I → Ext a b) (c : J → Ext a b) (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0)
    (h : ∀ i j, Rel (A i j) (r i * c j * pencil (A i j) (B i j))) :
    finrank (K a b) (ker A.mulVecLin) ≤ finrank (K a b) (ker B.mulVecLin) := by
  let P := Matrix.of fun i j => pencil (A i j) (B i j)
  let Q := Matrix.of fun i j => r i * c j * P i j
  have first : finrank (K a b) (ker A.mulVecLin) ≤ finrank (Ext a b) (ker Q.mulVecLin) :=
    Good.nullity (incR_inj a b) (ψ:=specialize a b) h
  have last : finrank (Ext a b) (ker P.mulVecLin) ≤ finrank (K a b) (ker B.mulVecLin) := by
    apply Good.nullity (φ:=inc) (ψ:=Polynomial.evalRingHom 0) inc_inj
    intro i j
    change Red (pencil (A i j) (B i j)) (B i j)
    have e := (Red.const (B i j)).add (eps_red.mul (Red.const (A i j - B i j)))
    simpa [pencil,t,emb] using e
  refine first.trans (le_trans ?_ last)
  have mem (f : ker Q.mulVecLin) : (fun j => c j * f.val j) ∈ ker P.mulVecLin := by
    apply mem_ker.mpr
    funext i
    apply (mul_eq_zero.mp _).resolve_left (hr i)
    rw [← Pi.zero_apply (M:=fun _ : I => Ext a b) i,← mem_ker.mp f.property]
    simp only [Q,mulVecLin_apply,mulVec,dotProduct,of_apply,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  let u : ker Q.mulVecLin →ₗ[Ext a b] ker P.mulVecLin :=
    { toFun := fun f => ⟨_,mem f⟩
      map_add' := by intros; apply Subtype.ext; funext; simp [mul_add]
      map_smul' := by intros; apply Subtype.ext; funext; simp [mul_left_comm] }
  apply LinearMap.finrank_le_finrank_of_injective (f:=u)
  intro f g e
  apply Subtype.ext
  funext j
  exact mul_left_cancel₀ (hc j) (congrFun (congrArg Subtype.val e) j)
end

lemma pself (u : K a b) : pencil u u = emb a b u := by simp [pencil]
lemma pzero (u : K a b) : pencil u 0 = t a b * emb a b u := by simp [pencil]
lemma relzero (s : Ext a b) : Rel 0 (s * pencil 0 0) := by
  rw [pself,map_zero,mul_zero]; exact Good.zero

def row (a b l m L N : ℕ) :=
  Sum.elim (Sum.elim
    (fun i : Box L N (a+b+1) => wt a b * deg a b i)
    (fun i : Box L N (a+b+1) => wt a b * deg a b i))
    (Sum.elim (fa a b (m:=m)) (fb a b (l:=l)))

def col (a b l m L N : ℕ) :=
  Sum.elim (Sum.elim
    (fun i : Box l m (a+b+1) => deg a b i)
    (fun i : Box l m (a+b+1) => deg a b i))
    (Sum.elim (fun r : O b × Fin L => (wt a b)⁻¹ * fb a b r)
      (fun r : O a × Fin N => (wt a b)⁻¹ * fa a b r))

lemma wt_ne (a b : ℕ) : wt a b ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero (tau_ne _))) (pow_ne_zero _ (tau_ne _))

lemma cancellation (d f z : Ext a b) :
    wt a b * d * ((wt a b)⁻¹ * f) * z = f * d * z := by
  field_simp [wt_ne]

def full (G : B1 a b n) (v : Fin n) (l m L N : ℕ) (s : K a b) :=
  fromBlocks (moments G v l m L N) (dual a b L N s) (mix a b l m s) 0

lemma ax_cross (r : O a × Fin m) (i : Box l m (a+b+1)) :
    Rel (x r.1 * zeroA a b l m r i)
      (fa a b r * deg a b i * pencil (x r.1 * zeroA a b l m r i) 0) := by
  rw [pzero,map_mul]
  convert (rx r.1).mul (ra r i) using 1;ring

lemma by_cross (r : O b × Fin l) (i : Box l m (a+b+1)) :
    Rel ((y r.1)⁻¹ * zeroB a b l m r i)
      (fb a b r * deg a b i * pencil ((y r.1)⁻¹ * zeroB a b l m r i) 0) := by
  rw [pzero,map_mul]
  convert (ryi r.1).mul (rb r i) using 1;ring

lemma specialize_full (G : B1 a b n) (v : Fin n) (l m L N : ℕ) :
    finrank (K a b) (ker (full G v l m L N 1).mulVecLin) ≤
      finrank (K a b) (ker (full G v l m L N 0).mulVecLin) := by
  apply transfer (row a b l m L N) (col a b l m L N)
  · rintro ((i|i)|(r|r)) <;> simp [row,deg,fa,fb,wt_ne,t,tau_ne]
  · rintro ((i|i)|(r|r)) <;> simp [col,deg,fa,fb,wt_ne,t,tau_ne]
  rintro ((i|i)|(r|r)) ((u|u)|(z|z)) <;>
    simp only [full,moments,dual,mix,row,col,Sum.elim_inl,Sum.elim_inr,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      transpose_apply,of_apply,Matrix.zero_apply,one_mul,zero_mul,cancellation]
  all_goals first
    | exact relzero _
    | exact ax_cross _ _
    | exact by_cross _ _
    | rw [pself];exact rtest G v _ _
    | rw [pself];exact ra _ _
    | rw [pself];exact rb _ _

#print axioms specialize_full
end
end Harborth.TwoOdd47.Paired
