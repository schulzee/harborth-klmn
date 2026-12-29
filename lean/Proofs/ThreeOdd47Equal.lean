import ThreeOdd47Read
open Harborth.TwoEven47 (atNodes recover)
open Harborth.Even47 (A weight)
namespace Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} {w : Fin n → K a d}
theorem front_short (hs : l+m ≤ a+d+1-2*j) (f : PolyBox l m a d) (i : Left (a+d+1) t) :
    (front t f i).degree < ↑(a+d+1-1-2*j) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro r _
  split
  · rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by norm_cast; omega)
  exact Submodule.zero_mem _

theorem equal_front (hj : j ≤ min a d) (hy : Function.Injective w) (ht : t ≤ n)
    {f : PolyBox (a+1-j) (d-j) a d} {g : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (hg : g ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (eq : atNodes w (traceA (K a d) a d j) f = atNodes w (traceB (K a d) a d j) g)
    (i : Left (a+d+1) t) : front t f i = front t g i := by
  let o : Right (a+d+1) n t → O a → O d → K a d := 0
  have e := (read_lift (l:=a+1) (m:=d) (j:=j) w (by omega) true hf o).trans (eq.trans (read_lift (l:=a) (m:=d+1) (j:=j) w (by omega) false hg o).symm)
  let F : degreeLT (K a d) (a+d+1-1-2*j) := ⟨front t f i,mem_degreeLT.mpr (front_short (j:=j) (by omega) f i)⟩
  let G : degreeLT (K a d) (a+d+1-1-2*j) := ⟨front t g i,mem_degreeLT.mpr (front_short (j:=j) (by omega) g i)⟩
  suffices H : F = G from congrArg Subtype.val H
  apply (degreeLTEquiv _ _).injective
  funext z
  let v (m : Fin t) := (front t f (i.1,m)).coeff z.val - (front t g (i.1,m)).coeff z.val
  have hz : v = 0 := by
    apply recover hy (by simpa using ht)
    intro c
    simp only [v,sub_mul,sum_sub_distrib,sub_eq_zero]
    exact congrFun (congrFun e c) (z,i.1)
  exact sub_eq_zero.mp (congrFun hz i.2)

def xy (r : T a d) : K a d := node (.inl r)
def nodes (i : A (a+d+1)) : K a d := xy (ix a d i)
theorem nodes_inj : Function.Injective (nodes (a:=a) (d:=d)) :=
  (independent a d).injective.comp (Sum.inl_injective.comp (ix a d).injective)

variable (B : B1 a d n) (b : Fin n)
abbrev block := cut B
def labels (r : A (a+d+1)) : K a d := lam (ix a d r)
def Qtarget (w : Fin n → K a d) (t : ℕ) := Qspace (block B) labels w b nodes t
def Ptarget (w : Fin n → K a d) (t : ℕ) := Pspace (block B) labels w b nodes t

theorem forceAll (nodes : A (a+d+1) → T a d) (hn : Function.Injective nodes) (hk : 3 ≤ a+d+1)
    (W : ℕ → A (a+d+1) → K a d)
    (h₁ : ∀ h < a+d+1, ∀ i, W h i = lam (nodes i)^h * W 0 i)
    (h₂ : ∀ h < a+d+1, ∀ e < a+d+1, ∑ i, weight (fun r => node (.inl (nodes r))) i *
       node (.inl (nodes i))^e * W h i = 0) :
    ∀ h < a+d+1, ∀ i, W h i = 0 := by
  let x (i) := node (.inl (nodes i))
  have hx : Function.Injective x := (independent a d).injective.comp (Sum.inl_injective.comp hn)
  have h := distinguish_any (n:=a+d+1) (by omega) (by omega) hk nodes hn (fun i => weight x i * W 0 i) (by
    intro e h
    rw [← h₂ h.val h.isLt e.val e.isLt]
    refine sum_congr rfl fun i _ => ?_
    rw [h₁ h.val h.isLt]
    unfold x
    ring)
  intro b hb i
  have z := (mul_eq_zero.mp (show weight x i * W 0 i = 0 from congrFun h i)).resolve_left
    (Even47.Ordered.weight_nonzero hx i)
  rw [h₁ b hb,z,mul_zero]

theorem zero_front (hk : 3 ≤ a+d+1)
    {v : Vec (a+d+1) n t (K a d)} (hv : v ∈ Qtarget B b w t)
    (hz : ∀ i, v (.inl i) = 0) : v = 0 := by
  obtain ⟨hw,hu⟩ := mem_space.mp hv
  funext j
  cases j with
  | inl j => exact hz j
  | inr j =>
    let W (h : ℕ) (r : A (a+d+1)) :=
      if e : h < a+d+1 then (v (.inr (⟨h,e⟩,j.2))).eval (nodes r) else 0
    have rel (h : ℕ) (hh : h < a+d+1) (r : A (a+d+1)) :
        W h r = labels r ^ h * W 0 r := by
      have z := (mem_Q (block B) labels w b r _).mp (hu r) (⟨h,hh⟩,j.2)
      simpa only [W,dif_pos hh,dif_pos (show 0 < a+d+1 by omega),diff,ev_apply,hz,eval_zero,
        mul_zero,sum_const_zero,zero_add] using z
    have all := forceAll (ix a d) (ix a d).injective hk W rel (by
      intro h hh i hi
      simp only [W,dif_pos hh]
      exact low_mu nodes (by omega) nodes_inj (mem_box.mp hw (.inr (⟨h,hh⟩,j.2))) _ hi.le)
    apply eq_of_degrees_lt_of_eval_index_eq univ nodes_inj.injOn
    · exact lt_of_lt_of_le (mem_box.mp hw _) (by rw [card_univ,Fintype.card_fin];norm_cast;simp only [k];omega)
    · rw [Pi.zero_apply,degree_zero]; exact WithBot.bot_lt_coe _
    intro r _
    simpa only [W,dif_pos j.1.isLt,Pi.zero_apply,eval_zero] using all j.1.val j.1.isLt r

#print axioms equal_front
#print axioms zero_front
end
end Harborth.ThreeOdd47.Mixed

