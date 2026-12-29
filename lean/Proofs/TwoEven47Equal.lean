import TwoEven47Read
namespace Harborth.TwoEven47
open Even47 Finset Polynomial Harborth.EvenStage.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ} {y : Fin n → K a d}
theorem front_short (f : PolyBox a d j) (i : Left (a+d) t) :
    (front t f i).degree < ↑((a-j)+(d-j)-1) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro r _
  split
  · rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by norm_cast; omega)
  exact Submodule.zero_mem _

theorem equal_front (hy : Function.Injective y) (ht : t ≤ n)
    {f g : PolyBox a d j} (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (hg : g ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (eq : atNodes y (traceMap a d j) f = atNodes y (traceMap a d j) g)
    (i : Left (a+d) t) : front t f i = front t g i := by
  let o : Right (a+d) n t → A a → A d → K a d := 0
  have e := (read_lift y hf o).trans (eq.trans (read_lift y hg o).symm)
  let F (p : PolyBox a d j) : degreeLT (K a d) ((a-j)+(d-j)-1) :=
    ⟨front t p i,mem_degreeLT.mpr (front_short p i)⟩
  suffices H : F f = F g from congrArg Subtype.val H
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
def nodes (i : A (a+d)) : K a d := xy (index a d i)
theorem nodes_inj : Function.Injective (nodes (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp (index a d).injective)

variable (B : Table a d n) (b : Fin n)
abbrev block := merged (index a d) B
def Qtarget (y : Fin n → K a d) (t : ℕ) := Qspace (block B) labels y b nodes t
def Ptarget (y : Fin n → K a d) (t : ℕ) := Pspace (block B) labels y b nodes t

theorem zero_front (hk : 2 ≤ a+d)
    {v : Vec (a+d) n t (K a d)} (hv : v ∈ Qtarget B b y t)
    (hz : ∀ i, v (.inl i) = 0) : v = 0 := by
  obtain ⟨hw,hu⟩ := mem_space.mp hv
  funext j
  cases j with
  | inl j => exact hz j
  | inr j =>
    let W (h : ℕ) (r : A (a+d)) :=
      if e : h < a+d then (v (.inr (⟨h,e⟩,j.2))).eval (nodes r) else 0
    have rel (h : ℕ) (hh : h < a+d) (r : A (a+d)) :
        W h r = labels r ^ h * W 0 r := by
      have z := (mem_Q (block B) labels y b r _).mp (hu r) (⟨h,hh⟩,j.2)
      simpa only [W,dif_pos hh,dif_pos (show 0 < a+d by omega),diff,ev_apply,hz,eval_zero,
        mul_zero,sum_const_zero,zero_add] using z
    have all := force (index a d) (index a d).injective hk W rel (by
      intro h hh i hi
      simp only [W,dif_pos hh]
      exact low_mu nodes (by omega) nodes_inj (mem_box.mp hw (.inr (⟨h,hh⟩,j.2))) _ hi.le)
    apply eq_of_degrees_lt_of_eval_index_eq univ nodes_inj.injOn
    · exact lt_of_lt_of_le (mem_box.mp hw _) (by rw [card_univ,Fintype.card_fin];norm_cast;omega)
    · rw [Pi.zero_apply,degree_zero]; exact WithBot.bot_lt_coe _
    intro r _
    simpa only [W,dif_pos j.1.isLt,Pi.zero_apply,eval_zero] using all j.1.val j.1.isLt r

#print axioms equal_front
#print axioms zero_front
end
end Harborth.TwoEven47
