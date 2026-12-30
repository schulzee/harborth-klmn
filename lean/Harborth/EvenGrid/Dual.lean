import Harborth.Count.Common.Path
import Harborth.Count.Even.Restrict
import Harborth.Count.Common.Slot
import Harborth.Count.Even.Paths

/-!
# Injectivity for an even grid: Dual
Paper: Section `sec:even`, Proposition `prop:inj`.
Parts: Dual, Mask, ExchangeBase. Last result: `uy`.
-/

/-! ### Dual -/
section
namespace Harborth.EvenGrid
open Harborth.Lists.Positive.Filtration Module Polynomial Finset
open scoped Matrix
noncomputable section
variable {K α : Type} [Field K] [Fintype α] {n t : ℕ}
variable (y : Fin n → K)

omit [Fintype α] in
theorem rect_nullity (M : Fin n → (α → K) →ₗ[K] (α → K))
    (hy : Function.Injective y) (ht : t ≤ n) :
    nullity y M t (n-t) = D y (fun i => graph (M i)) t := by
  have proj : (LinearMap.ker (moments y M t (n-t))).map (box K α t).subtype =
      (space y (fun i => graph (M i)) t).map left := by
    refine le_antisymm (projection y M hy le_rfl (by omega)) ?_
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨b,g⟩ := mem_space.mp hp
    let q : box K α t := ⟨left p,mem_box.mpr fun a => mem_box.mp b (.inl a)⟩
    refine ⟨q,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext u a
    apply (moment_iff_fin hy (fun i => M i (ev (y i) q.val) a) (n-t)).mpr _ u.val u.isLt
    refine ⟨p (.inr a),?_,fun i => ?_⟩
    · rw [Nat.sub_sub_self ht]
      exact mem_box.mp b _
    exact (congrFun ((graph_mem _).mp (g i)) a).symm
  have h := (LinearEquiv.ofInjective _ (left_injective y M hy ht)).finrank_eq
  rw [LinearMap.range_domRestrict,← proj,Submodule.finrank_map_subtype_eq] at h
  exact congrArg Int.ofNat h.symm

variable (M : Fin n → Matrix α α K)
def graphs := fun i => graph (M i).mulVecLin
def dualGraphs := fun i => graph (M i)ᵀ.mulVecLin

theorem dual_dim (hy : Function.Injective y) (ht : t ≤ n) :
    D y (dualGraphs M) t = (2*(t:ℤ)-n)*Fintype.card α + D y (graphs M) (n-t) := by
  unfold dualGraphs graphs
  rw [← rect_nullity y _ hy ht,← rect_nullity y _ hy (Nat.sub_le n t),
    Nat.sub_sub_self ht,matrix_nullity,matrix_nullity,mirror,Matrix.rank_transpose,
    Int.natCast_sub ht]
  ring

variable [Infinite K]
theorem degree_sums (hy : Function.Injective y) :
    ∑ e ∈ range (n+1), w (D y (graphs M)) e = 2*Fintype.card α ∧
    ∑ e ∈ range (n+1), (e:ℤ)*w (D y (graphs M)) e = n*(Fintype.card α : ℤ) := by
  have top := gain_top y (graphs M)
  rw [Fintype.card_fin,Fintype.card_sum,Nat.cast_add,← two_mul] at top
  change k (D y (graphs M)) n = 2 * (Fintype.card α:ℤ) at top
  have last : D y (graphs M) n = n*(Fintype.card α : ℤ) := by
    have h := space_dim hy (graphs M)
    rw [Fintype.card_fin] at h
    have q (i : Fin n) : finrank K (graphs M i) = Fintype.card α := graph_dim (M i).mulVecLin
    simp only [D,h,q,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_mul]
  rw [sum_w,sum_ew _ (D_zero y _),top,last]
  exact ⟨rfl,by ring⟩

theorem dual_list (hy : Function.Injective y) (ht : t ≤ n) :
    D y (dualGraphs M) t =
      ∑ e ∈ range (n+1), max ((t:ℤ)-(n-e:ℤ)) 0 * w (D y (graphs M)) e := by
  obtain ⟨mass,first⟩ := degree_sums y M hy
  have split (e : ℕ) :
      max ((t:ℤ)-(n-e:ℤ)) 0 = max (((n-t:ℕ):ℤ)-e) 0 + (t-n:ℤ) + e := by omega
  simp_rw [split,add_mul,sum_add_distrib,← mul_sum,mass,first]
  rw [← reconstruct_D _ (D_zero y _) (Nat.sub_le n t),dual_dim y M hy ht]
  ring

theorem list_cost (hy : Function.Injective y) (ht : t ≤ n/2) :
    cost n (w (D y (graphs M))) t =
      D y (graphs M) (n/2-t) + D y (dualGraphs M) (n/2-t) := by
  rw [dual_list y M hy (by omega),reconstruct_D _ (D_zero y _) (show n/2-t ≤ n by omega),
    ← sum_add_distrib]
  simp only [cost,charge,Int.natCast_sub ht,add_mul]

end
end Harborth.EvenGrid
end

/-! ### Mask -/
section
namespace Harborth.EvenGrid
open Harborth.Cycles Common Finset Harborth.Chains.Pencil Harborth.Upper
noncomputable section
variable {a d n : ℕ}
abbrev Ed (a d n : ℕ) := Edge (2*a) (2*d) n
variable (B : EvenGrid.Table a d n) (b c : Fin n)

def tri (p : A a) (q : A d) : Fin 3 → Ed a d n :=
  ![.inl (p,q),starC b (.inl p),starC b (.inr q)]
def rect (r t : T a d) : Fin 4 → Ed a d n :=
  ![starC c r,starC b r,starC c t,starC b t]

theorem tri_cycle (p : A a) (q : A d) : Closed (tri b p q) 1 := by
  intro f
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.one_apply,one_mul,
    tri,Matrix.cons_val_zero,Matrix.cons_val_succ,starC,Sum.elim_inl,Sum.elim_inr,
    Chains.PL.first,Chains.PL.lastV,ends]
  ring_nf <;> simp [show (2:F) = 0 by decide]

theorem rect_cycle (r t : T a d) : Closed (rect b c r t) 1 := by
  intro f
  cases r <;> cases t <;>
    simp [Fin.sum_univ_succ,rect,starC,Chains.PL.first,Chains.PL.lastV,ends] <;> ring_nf <;> simp [show (2:F) = 0 by decide]

def entry (e f : Ed a d n) : K a d := algebraMap F (K a d) (B.bit e f)

theorem pair_cycle {ι κ : Type} [Fintype ι] [Fintype κ]
    {e : ι → Ed a d n} {f : κ → Ed a d n} (h : Closed e 1) (g : Closed f 1) :
    ∑ i, ∑ j, entry B (e i) (f j) = 0 := by
  have u := B.products _ _ (pad_cycle _ h) (pad_cycle _ g)
  have bits : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by
    intro z
    rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) z with l|l <;> simp [l]
  simp_rw [bits,mul_assoc,← mul_sum,pad_sum,Pi.one_apply,one_mul] at u
  simpa only [map_sum,map_zero,entry] using congrArg (algebraMap F (K a d)) u

def changeBit (e : Ed a d n) (r : T a d) :=
  entry B e (starC c r) + entry B e (starC b r)
def changeStar (z r t : T a d) :=
  changeBit B b c (starC b z) r + changeBit B b c (starC b z) t

theorem mask_change (p : A a) (q : A d) (r t : T a d) :
    changeBit B b c (.inl (p,q)) r =
      changeBit B b c (.inl (p,q)) t +
      changeStar B b c (.inl p) r t + changeStar B b c (.inr q) r t := by
  have u := pair_cycle B (tri_cycle b p q) (rect_cycle b c r t)
  simp [Fin.sum_univ_succ,tri,rect] at u
  unfold changeStar changeBit
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  exact Eq.trans (by ac_rfl) u

end
end Harborth.EvenGrid
end

/-! ### ExchangeBase -/
section
namespace Harborth.EvenGrid.Exchange
open Common Common.Ordered Common.Path Finset MvPolynomial
noncomputable section
variable {a d : ℕ}

def side : T a d ≃ T d a := Equiv.sumComm _ _
def edge : E a d ≃ E d a := Equiv.sumCongr (Equiv.prodComm _ _) side
def point : V a d ≃ V d a := Equiv.optionCongr side

theorem edge_edge (e : E a d) : edge (edge e) = e := by rcases e with e|p|q <;> rfl

theorem incident (e f : E a d) :
    Disjoint (Common.ends (edge e)) (Common.ends (edge f)) ↔ Disjoint (Common.ends e) (Common.ends f) := by
  rcases e with p|i|j <;> rcases f with q|k|l <;>
    simp [edge,side,Common.ends,Finset.disjoint_left,and_comm]

theorem ends_edge (v : V a d) (e : E a d) :
    point v ∈ Common.ends (edge e) ↔ v ∈ Common.ends e := by
  rcases v with _|⟨i|j⟩ <;> rcases e with p|k|l <;> simp [point,edge,side,Common.ends,or_comm]

theorem boundary_edge (x : E a d → F) (h : boundary x = 0) :
    boundary (fun e : E d a => x (edge e)) = 0 := by
  funext v
  obtain ⟨i,rfl⟩ := point.surjective v
  rw [boundary,← (edge : E a d ≃ E d a).sum_comp]
  simp only [ends_edge,edge_edge]
  exact congrFun h i

def graph (D : B1 a d) : B1 d a where
  R e f := D.R (edge e) (edge f)
  diag e := D.diag _
  incident e f h g := D.incident _ _ (edge.injective.ne h) (mt (incident e f).mp g)
  separate e f h := D.separate _ _ ((incident e f).mpr h)
  cycles x y hx hy := by
    have h := D.cycles _ _ (boundary_edge x hx) (boundary_edge y hy)
    rw [← (edge : E d a ≃ E a d).sum_comp] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro e _
    rw [← (edge : E d a ≃ E a d).sum_comp
      (fun f => x (edge (edge e)) * y (edge f) * D.R (edge e) f)]
    simp only [edge_edge]

def scalar : K a d ≃+* K d a :=
  IsFractionRing.ringEquivOfRingEquiv
    (renameEquiv F (Equiv.sumCongr (side : T a d ≃ T d a) (side : T a d ≃ T d a))).toRingEquiv

theorem sx (p : A a) : scalar (s (d:=d) p) = u p := by
  rw [s,node,scalar,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_ringEquiv,renameEquiv_apply,rename_X]
  rfl
theorem uy (q : A d) : scalar (u (a:=a) q) = s q := by
  rw [u,node,scalar,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_ringEquiv,renameEquiv_apply,rename_X]
  rfl

end
end Harborth.EvenGrid.Exchange
end
