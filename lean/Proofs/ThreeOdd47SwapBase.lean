import ThreeOdd47TransferTests
import ThreeOdd47MaskSplit
namespace Harborth.ThreeOdd47.Slot.Swap
open Harborth.Upper (Edge Separate ends)
open Harborth.BasePaper Harborth.Ribbon Harborth.BasePaper.Pencil
open Harborth.Even47 (F weight)
open MvPolynomial Finset
noncomputable section
variable {a b l m n : ℕ}
set_option maxHeartbeats 1200000

def edge : Edge l m n ≃ Edge m l n where
  toFun := Sum.elim (fun p => .inl p.swap)
    (Sum.elim (fun p => .inr (.inr p.swap)) (fun p => .inr (.inl p.swap)))
  invFun := Sum.elim (fun p => .inl p.swap)
    (Sum.elim (fun p => .inr (.inr p.swap)) (fun p => .inr (.inl p.swap)))
  left_inv := by rintro (p|p|p) <;> rfl
  right_inv := by rintro (p|p|p) <;> rfl

theorem sep (e d : Edge l m n) : Separate (edge e) (edge d) ↔ Separate e d := by
  rcases e with p|p|p <;> rcases d with q|q|q <;>
    simp [Separate,ends,edge,and_comm]

theorem cyc (z : Edge l m n → F) (h : cycle PL.first PL.lastV z) :
    cycle PL.first PL.lastV (fun e : Edge m l n => z (edge e)) := by
  intro v
  rw [← (edge : Edge l m n ≃ Edge m l n).sum_comp,← (edge : Edge l m n ≃ Edge m l n).sum_comp
    (fun e => if PL.lastV e = v then z (edge e) else 0),add_comm]
  rcases v with i|j|k
  · simpa [Fintype.sum_sum_type,PL.first,PL.lastV,ends,edge] using h (.inr (.inl i))
  · simpa [Fintype.sum_sum_type,PL.first,PL.lastV,ends,edge] using h (.inl j)
  · simpa [Fintype.sum_sum_type,PL.first,PL.lastV,ends,edge] using h (.inr (.inr k))

def graph (G : B1 a b 1) : B1 b a 1 where
  bit e d := G.bit (edge e) (edge d)
  diag e := G.diag _
  adj e d ne ns := G.adj _ _ (edge.injective.ne ne) (mt (sep e d).mp ns)
  disjoint e d s := G.disjoint _ _ ((sep e d).mpr s)
  products x y hx hy := by
    have h := G.products _ _ (cyc x hx) (cyc y hy)
    rw [← (edge : Edge (2*b+1) (2*a+1) 1 ≃ _).sum_comp] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro e _
    rw [← (edge : Edge (2*b+1) (2*a+1) 1 ≃ _).sum_comp
      (fun d => x (edge (edge e)) * y (edge d) * ZMod.castHom (dvd_refl 2) F (G.bit (edge e) d))]
    have inv (d : Edge (2*b+1) (2*a+1) 1) : edge (edge d) = d := by rcases d with p|p|p <;> rfl
    simp only [inv]

#print axioms graph

def scalar : K a b ≃+* K b a :=
  IsFractionRing.ringEquivOfRingEquiv
    (renameEquiv F (Equiv.sumCongr (Equiv.sumComm (O a) (O b)) (Equiv.sumComm (O a) (O b)))).toRingEquiv

theorem sx (p : O a) : scalar (x (h:=b) p) = y p := by
  rw [x,node,scalar,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_ringEquiv,renameEquiv_apply,rename_X]
  rfl

theorem sy (q : O b) : scalar (y (a:=a) q) = x q := by
  rw [y,node,scalar,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_ringEquiv,renameEquiv_apply,rename_X]
  rfl

def perm : Fin 4 ≃ Fin 4 :=
  ⟨![1,0,3,2],![1,0,3,2],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

def poly : Poly a b ≃+* Poly b a :=
  (mapEquiv (Fin 4) scalar).trans (renameEquiv (K b a) perm).toRingEquiv

theorem poly_X (i : Fin 4) : poly (X i : Poly a b) = X (perm i) := by
  simp [poly]

theorem poly_smul (c : K a b) (f : Poly a b) : poly (c • f) = scalar c • poly f := by
  simp [poly,smul_eq_C_mul]

theorem poly_mono (i j s t : ℕ) : poly (mono i j s t : Poly a b) = mono j i t s := by
  simp only [mono,map_mul,map_pow,poly_X]
  change (X 1 : Poly b a) ^ i * X 0 ^ j * X 3 ^ s * X 2 ^ t = _
  ac_rfl

theorem poly_xi : poly (xi : Poly a b) = eta := by rw [xi,map_add,poly_X,poly_X];rfl
theorem poly_eta : poly (eta : Poly a b) = xi := by rw [eta,map_add,poly_X,poly_X];rfl
theorem poly_wz : poly (wz : Poly a b) = wz := by
  change poly (xi * eta : Poly a b) = xi * eta
  rw [map_mul,poly_xi,poly_eta,mul_comm]

theorem poly_rev (f : Poly a b) : poly (rev f) = rev (poly f) := by
  induction f using Transfer.by_mono with
  | h => rw [rev_mono,poly_mono,poly_mono,rev_mono]
  | z => simp [rev]
  | add _ _ i j => simp only [rev,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [rev,map_smul,poly_smul] at *; rw [i]

theorem eval_poly (p q : Grid a b) (f : Poly a b) :
    atPair p.swap q.swap (poly f) = scalar (atPair p q f) := by
  induction f using Transfer.by_mono with
  | h => simp only [poly_mono,at_mono,map_mul,map_pow,sx,sy,Prod.fst_swap,Prod.snd_swap];ac_rfl
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [poly_smul,map_smul,smul_eq_mul,map_mul,i]


theorem wt_swap (p : Grid a b) : wt p.swap = scalar (wt p) := by
  simp [wt,Even47.weight,map_prod,sx,sy,mul_comm]

theorem fold_poly (C : Kernel a b) (D : Kernel b a)
    (h : ∀ p q, D p.swap q.swap = scalar (C p q)) (f : Poly a b) :
    fold D (poly f) = scalar (fold C f) := by
  rw [fold_apply,fold_apply,map_sum,← (Equiv.prodComm (O a) (O b)).sum_comp]
  apply sum_congr rfl
  intro p _
  rw [map_sum,← (Equiv.prodComm (O a) (O b)).sum_comp]
  apply sum_congr rfl
  intro q _
  change wt p.swap * wt q.swap * D p.swap q.swap * atPair p.swap q.swap (poly f) = _
  rw [wt_swap,wt_swap,h,eval_poly]
  simp only [map_mul]

theorem bit (z : F) : scalar (algebraMap F (K a b) z) = algebraMap F (K b a) z := by
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) z with rfl|rfl <;> simp

variable (G : B1 a b 1)

theorem M_poly (f : Poly a b) : M (graph G) (poly f) = scalar (M G f) := by
  apply fold_poly
  intro p q
  rw [spoke,spoke,map_add,add_comm]
  unfold Mixed.entry
  rw [bit,bit]
  rfl

theorem rect_swap (p q : Grid a b) : rect (graph G) p.swap q.swap = scalar (rect G p q) := by
  unfold rect Mixed.entry
  rw [bit]
  rfl

theorem col_poly (f : Poly a b) : fold (col (graph G)) (poly f) = scalar (fold (row G) f) := by
  apply fold_poly
  intro p q
  simp only [col,row,Prod.fst_swap,Prod.snd_swap,rect_swap,apply_ite scalar,map_zero]

theorem row_poly (f : Poly a b) : fold (row (graph G)) (poly f) = scalar (fold (col G) f) := by
  apply fold_poly
  intro p q
  simp only [col,row,Prod.fst_swap,Prod.snd_swap,rect_swap,apply_ite scalar,map_zero]

theorem all_vanish (f : Poly a b) (hf : ordered G f = 0)
    (p q : Grid a b) (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2)
    (h : G.bit (.inl p) (.inl q) = 1) : atPair p q f = 0 := by
  rcases lt_or_gt_of_ne hp with l|l
  · let z : ↥(crossings G) := ⟨(p,q),mem_filter.mpr ⟨mem_univ _,l,hq,h⟩⟩
    exact congrFun (congrArg Prod.fst hf) z
  rw [symm_bit G p q hp hq] at h
  let z : ↥(crossings G) := ⟨(q,p),mem_filter.mpr ⟨mem_univ _,l,hq.symm,h⟩⟩
  exact congrFun (congrArg Prod.snd hf) z

theorem vanish (f : Poly a b) (hf : ordered G f = 0) :
    ordered (graph G) (poly f) = 0 := by
  have zero (p q : Grid b a) (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2)
      (h : (graph G).bit (.inl p) (.inl q) = 1) : atPair p q (poly f) = 0 := by
    change atPair p.swap.swap q.swap.swap (poly f) = 0
    rw [eval_poly,all_vanish G f hf _ _ hq hp h,map_zero]
  apply Prod.ext
  · funext z
    obtain ⟨l,n,h⟩ := (mem_filter.mp z.property).2
    exact zero _ _ l.ne n h
  · funext z
    obtain ⟨l,n,h⟩ := (mem_filter.mp z.property).2
    rw [symm_bit (graph G) _ _ l.ne n] at h
    exact zero _ _ l.ne.symm n.symm h


#print axioms M_poly
#print axioms vanish
end
end Harborth.ThreeOdd47.Slot.Swap
