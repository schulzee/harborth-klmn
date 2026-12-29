import SpokeTensorPoly
import SpokeNoPoleSample
import SpokeCoupledTarget
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

abbrev Terms (p : Index a d h) := Fin (p.k-h+1)
def cx (p : Index a d h) (i : Terms p) : Fin (d+1) :=
  ⟨min p.j d - (p.k-h) + (p.k-h-i.val),by have := p.hk; omega⟩
def cy (p : Index a d h) (i : Terms p) : Fin (a+1) :=
  ⟨p.j-d+i.val,by have := p.hk; have := p.hj; omega⟩
def coeffT (p : Index a d h) (i : Terms p) := (p.k-h).choose i.val

lemma pol_expand (p : Index a d h) (x y : K) :
    pol p x y = ∑ i : Terms p, (coeffT p i : K) * (x ^ (cx p i).val * y ^ (cy p i).val) := by
  rw [pol,add_comm x y,add_pow,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [coeffT,cx,cy,pow_add]
  ring

def cellT (i j : Fin (d+1)) (k l : Fin (a+1)) : Tensor K a d :=
  fun r t => if r = i then if t = j then monoBiv k l else 0 else 0

def evalT (x y X Y : K) : Tensor K a d →ₗ[K] K where
  toFun V := ev _ y Y (sample V x X)
  map_add' := by intros; simp only [sample,Pi.add_apply,smul_add,sum_add_distrib,map_add]
  map_smul' := by
    intro c V
    simp only [sample,Pi.smul_apply,smul_comm _ c,map_sum,map_smul,
      RingHom.id_apply,smul_sum]

lemma evalT_cell (i j : Fin (d+1)) (k l : Fin (a+1)) (x y X Y : K) :
    evalT x y X Y (cellT i j k l) = (x ^ i.val * y ^ k.val) * (X ^ j.val * Y ^ l.val) := by
  change ev _ y Y (sample (cellT i j k l) x X) = _
  simp [sample,cellT,smul_ite,ev_apply,evalBiv_monoBiv]
  ring

def pairT (p q : Index a d h) : Tensor K a d :=
  ∑ i : Terms p, ∑ j : Terms q, ((coeffT p i : K) * coeffT q j) •
    cellT (cx p i) (cx q j) (cy p i) (cy q j)

lemma evalT_pair (p q : Index a d h) (x y X Y : K) :
    evalT x y X Y (pairT p q) = pol p x y * pol q X Y := by
  rw [pol_expand,pol_expand,sum_mul]
  simp only [pairT,map_sum,map_smul,smul_eq_mul,evalT_cell,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def convertTensor (A : Coupled.MatrixU K a d h) : Tensor K a d :=
  ∑ p, ∑ q, A p q • pairT p q

theorem convert_pol (A : Coupled.MatrixU K a d h) (x y X Y : K) :
    ev _ y Y (sample (convertTensor A) x X) =
    ∑ p, ∑ q, A p q * pol p x y * pol q X Y := by
  change evalT x y X Y (convertTensor A) = _
  simp only [convertTensor,map_sum,map_smul,smul_eq_mul,evalT_pair,mul_assoc]

#print axioms convert_pol
end
end Harborth.BasePaper.Spoke.NoPole
