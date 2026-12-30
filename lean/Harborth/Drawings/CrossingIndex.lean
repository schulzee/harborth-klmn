import Mathlib.Order.Interval.Set.Infinite
import Harborth.Drawings.RectangleIndex

/-!
# A crossing has index one
If two curves cross at a point (`CrossAt`), each small square around it has index one. If all zeros
in a rectangle are of this kind, the index is their number modulo two (`index_count`).
Part of the proof of Lemma `lem:table` and of Corollary `cor:iocr`.
-/

/-! ### ChartIndex -/
section
namespace Harborth.Transport
noncomputable section
open Set

variable {a b c d s t r : ℝ}

lemma turn_opposite {u v : ℝ → ℂ} (ab : a ≤ b) (hu : Continuous u) (hv : Continuous v)
    (nu : ∀ x ∈ Icc a b, u x ≠ 0) (nv : ∀ x ∈ Icc a b, v x ≠ 0)
    (opp : ∀ x ∈ Icc a b, v (a+b-x) = -u x) :
    turn v a b = turn u a b + (twist (u a) + twist (u b)) := by
  obtain ⟨w,h⟩ := lift_interval ab hv nv
  have m (x) (hx : x ∈ Icc a b) : a+b-x ∈ Icc a b := by
    rw [mem_Icc] at *; constructor <;> linarith
  have h' : Lift (fun x => -u x) a b (fun x => w (a+b-x)) :=
    ⟨by have := h.cont; fun_prop, fun x hx => (h.sq _ (m x hx)).trans (opp x hx),
      fun x hx => h.nz _ (m x hx)⟩
  rw [← turn_neg ab hu nu,h'.turn_eq ab,h.turn_eq ab,add_sub_cancel_right,add_sub_cancel_left,add_comm]

lemma index_odd {f : Point → ℂ} (ab : a ≤ b) (cd : c ≤ d) (hf : Continuous f)
    (hc : Clear f a b c d)
    (opp : ∀ x y, Rim a b c d x y → f (a+b-x,c+d-y) = -f (x,y)) :
    index f a b c d = 1 := by
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  have h₁ := left_mem_Icc.mpr cd
  have h₂ := right_mem_Icc.mpr cd
  have hor := turn_opposite ab (by fun_prop : Continuous fun x => f (x,c))
    (by fun_prop : Continuous fun x => f (x,d)) (fun x hx => hc x c ⟨hx,h₁,by simp⟩)
    (fun x hx => hc x d ⟨hx,h₂,by simp⟩) (fun x hx => by
      simpa using opp x c ⟨hx,h₁,by simp⟩)
  have ver := turn_opposite cd (by fun_prop : Continuous fun y => f (a,y))
    (by fun_prop : Continuous fun y => f (b,y)) (fun y hy => hc a y ⟨ha,hy,by simp⟩)
    (fun y hy => hc b y ⟨hb,hy,by simp⟩) (fun y hy => by
      simpa using opp a y ⟨ha,hy,by simp⟩)
  have cor : f (a,d) = -f (b,c) := by simpa using opp b c ⟨hb,h₁,by simp⟩
  have tw := twist_sum (hc b c ⟨hb,h₁,by simp⟩)
  rw [index,hor,ver,cor]
  grind

def coord : Point ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

def diff (f g : ℝ → Point) (p : Point) : ℂ := coord (f p.1) - coord (g p.2)

@[fun_prop] lemma continuous_diff {f g : ℝ → Point} (hf : Continuous f) (hg : Continuous g) :
    Continuous (diff f g) := by unfold diff; fun_prop

@[simp] lemma diff_zero {f g : ℝ → Point} {x y : ℝ} :
    diff f g (x,y) = 0 ↔ f x = g y := sub_eq_zero.trans coord.injective.eq_iff

lemma around_mono (s : ℝ) {r R : ℝ} (hr : r ≤ R) : around s r ⊆ around s R :=
  Icc_subset_Icc (sub_le_sub_left hr _) (add_le_add_right hr _)

lemma around_le (s : ℝ) (hr : 0 ≤ r) : s-r ≤ s+r := by linarith

lemma rim_ne_center {x y : ℝ} (hr : 0 < r) (h : Rim (s-r) (s+r) (t-r) (t+r) x y) :
    ¬ (x = s ∧ y = t) := by
  rintro ⟨rfl,rfl⟩
  rcases h.2.2 with h|h|h|h <;> linarith

/-- The reflected coordinate at intermediate time u. -/
def mirror (s u x : ℝ) := s + u * (s-x)

lemma mirror_mem {x u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hx : x ∈ around s r) :
    mirror s u x ∈ around s r := by
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hu
  have hr : 0 ≤ r := by linarith
  unfold mirror
  constructor <;> nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₁), mul_nonneg h₃ (sub_nonneg.mpr h₂)]

lemma mirror_fixed {x u : ℝ} (hu : 0 ≤ u) (h : x = mirror s u x) : x = s := by
  unfold mirror at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (1+u)*(x-s) = 0 by nlinarith)).resolve_left
    (by linarith))

/-- A local assertion at *every* sufficiently small positive radius. -/
def LocalIndex (f : Point → ℂ) (s t : ℝ) (i : Bit) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R → index f (s-r) (s+r) (t-r) (t+r) = i

theorem CrossAt.localIndex {f g : ℝ → Point} (h : CrossAt f g s t) :
    LocalIndex (diff f g) s t 1 := by
  obtain ⟨R,hR,k,hk,inj,hx,hy⟩ := h
  refine ⟨R,hR,fun r hr le => ?_⟩
  have ab := around_le s hr.le
  have cd := around_le t hr.le
  let H : ℝ → Point → ℂ := fun u p =>
    coord (k (p.1,mirror t u p.2)) - coord (k (mirror s u p.1,p.2))
  have cont : Continuous (Function.uncurry H) := by unfold Function.uncurry H mirror; fun_prop
  have clear (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : Clear (H u) (s-r) (s+r) (t-r) (t+r) := by
    intro x y rim e
    have mx := around_mono s le
    have my := around_mono t le
    have eq := inj (show (x,mirror t u y) ∈ around s R ×ˢ around t R from
      ⟨mx rim.1,my (mirror_mem hu rim.2.1)⟩) (show (mirror s u x,y) ∈ around s R ×ˢ around t R from
      ⟨mx (mirror_mem hu rim.1),my rim.2.1⟩) (coord.injective (sub_eq_zero.mp e))
    exact rim_ne_center hr rim ⟨mirror_fixed hu.1 (congrArg Prod.fst eq),
      mirror_fixed hu.1 (congrArg Prod.snd eq.symm)⟩
  have first : index (diff f g) (s-r) (s+r) (t-r) (t+r) = index (H 0) (s-r) (s+r) (t-r) (t+r) := by
    apply index_congr ab cd
    intro x y rim
    simp [H,mirror,diff,hx x (around_mono s le rim.1),hy y (around_mono t le rim.2.1)]
  rw [first,index_homotopy ab cd H cont clear]
  refine index_odd ab cd (by unfold H mirror; fun_prop) (clear 1 (right_mem_Icc.mpr zero_le_one)) ?_
  intro x y _
  have m (a b : ℝ) : a-r+(a+r)-b = mirror a 1 b := by unfold mirror; ring
  have mm (a b : ℝ) : mirror a 1 (mirror a 1 b) = b := by unfold mirror; ring
  simp only [H,m,mm,neg_sub]

end
end Harborth.Transport
end

/-! ### FiniteIndex -/
section
namespace Harborth.Transport
noncomputable section
open Set
variable {a b c d s t : ℝ} {f : Point → ℂ}

def zeros (f : Point → ℂ) (a b c d : ℝ) : Set Point :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc c d ∧ f p = 0}

lemma index_single (hf : Continuous f) (hc : Clear f a b c d)
    (hz : zeros f a b c d = {(s,t)}) (hi : LocalIndex f s t 1) :
    index f a b c d = 1 := by
  have mem : (s,t) ∈ zeros f a b c d := hz.symm ▸ mem_singleton _
  obtain ⟨hs,ht,h⟩ : s ∈ Icc a b ∧ t ∈ Icc c d ∧ f (s,t) = 0 := mem
  have n : ¬ (s = a ∨ s = b ∨ t = c ∨ t = d) := fun e => hc s t ⟨hs,ht,e⟩ h
  have unique (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) (e : f (x,y) = 0) :
      x = s ∧ y = t := by
    have hm : (x,y) ∈ zeros f a b c d := ⟨hx,hy,e⟩
    simpa [hz] using hm
  obtain ⟨R,hR,hr⟩ := hi
  obtain ⟨r,rp,le,ha,hb,h₁,h₂⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ a ≤ s-r ∧ s+r ≤ b ∧ c ≤ t-r ∧ t+r ≤ d := by
    let r := min R (min (min (s-a) (b-s)) (min (t-c) (d-t)))
    have pp : 0 < r := by
      simp only [r,lt_min_iff]
      grind
    have bounds : r ≤ R ∧ (r ≤ s-a ∧ r ≤ b-s) ∧ (r ≤ t-c ∧ r ≤ d-t) := by
      simp only [← le_min_iff]; exact le_rfl
    exact ⟨r,pp,bounds.1,by linarith [bounds.2.1.1],by linarith [bounds.2.1.2],
      by linarith [bounds.2.2.1],by linarith [bounds.2.2.2]⟩
  have clr {u v w z : ℝ} (au : a ≤ u) (us : u < s) (sv : s < v) (vb : v ≤ b)
      (cw : c ≤ w) (wt : w < t) (tz : t < z) (zd : z ≤ d) : Clear f u v w z := by
    rintro x y ⟨hx,hy,he⟩ heq
    obtain ⟨rfl,rfl⟩ := unique x y (Icc_subset_Icc au vb hx) (Icc_subset_Icc cw zd hy) heq
    grind
  have ab := around_le s rp.le
  have cd := around_le t rp.le
  have hcd : c ≤ d := ht.1.trans ht.2
  have left : index f a (s-r) c d = 0 := by
    apply index_zero ha hcd hf
    intro x hx y hy e
    have := (unique x y (Icc_subset_Icc le_rfl (ab.trans hb) hx) hy e).1
    linarith [hx.2]
  have right : index f (s+r) b c d = 0 := by
    apply index_zero hb hcd hf
    intro x hx y hy e
    have := (unique x y (Icc_subset_Icc (ha.trans ab) le_rfl hx) hy e).1
    linarith [hx.1]
  have bot : index f (s-r) (s+r) c (t-r) = 0 := by
    apply index_zero ab h₁ hf
    intro x hx y hy e
    have := (unique x y (Icc_subset_Icc ha hb hx) (Icc_subset_Icc le_rfl (cd.trans h₂) hy) e).2
    linarith [hy.2]
  have top : index f (s-r) (s+r) (t+r) d = 0 := by
    apply index_zero ab h₂ hf
    intro x hx y hy e
    have := (unique x y (Icc_subset_Icc ha hb hx) (Icc_subset_Icc (h₁.trans cd) le_rfl hy) e).2
    linarith [hy.1]
  have ct : c < t := by linarith
  have td : t < d := by linarith
  have sb : s < b := by linarith
  rw [index_split_x ⟨ha,ab.trans hb⟩ hcd hf hc,left,zero_add,
      index_split_x ⟨ab,hb⟩ hcd hf (clr ha (by linarith) sb le_rfl le_rfl ct td le_rfl),right,add_zero,
      index_split_y ab ⟨h₁,cd.trans h₂⟩ hf (clr ha (by linarith) (by linarith) hb le_rfl ct td le_rfl),
      bot,zero_add,index_split_y ab ⟨cd,h₂⟩ hf (clr ha (by linarith) (by linarith) hb h₁
        (by linarith) td le_rfl),top,add_zero,hr r rp le]

private lemma cut_exists {S : Set Point} (fin : S.Finite) (inj : InjOn Prod.fst S)
    (nt : S.Nontrivial) :
    ∃ x : ℝ, x ∉ Prod.fst '' S ∧ ∃ p ∈ S, ∃ q ∈ S, p.1 < x ∧ x < q.1 := by
  obtain ⟨p,hp,q,hq,ne⟩ := nt
  have aux (p q : Point) (hp : p ∈ S) (hq : q ∈ S) (lt : p.1 < q.1) :
      ∃ x : ℝ, x ∉ Prod.fst '' S ∧ ∃ p ∈ S, ∃ q ∈ S, p.1 < x ∧ x < q.1 := by
    obtain ⟨x,hx,hn⟩ := (Ioo_infinite lt).exists_notMem_finite (fin.image Prod.fst)
    exact ⟨x,hn,p,hp,q,hq,hx⟩
  rcases lt_or_gt_of_ne (show p.1 ≠ q.1 from fun e => ne (inj hp hq e)) with h|h
  · exact aux p q hp hq h
  · exact aux q p hq hp h

theorem index_count {a b : ℝ} (ab : a ≤ b) (cd : c ≤ d) (hf : Continuous f) (hc : Clear f a b c d)
    (fin : (zeros f a b c d).Finite) (inj : InjOn Prod.fst (zeros f a b c d))
    (hi : ∀ p ∈ zeros f a b c d, LocalIndex f p.1 p.2 1) :
    index f a b c d = ((zeros f a b c d).ncard : Bit) := by
  by_cases sub : (zeros f a b c d).Subsingleton
  · rcases (zeros f a b c d).eq_empty_or_nonempty with he|⟨⟨x,y⟩,h⟩
    · rw [he,ncard_empty,Nat.cast_zero]
      apply index_zero ab cd hf
      intro x hx y hy e
      have hm : (x,y) ∈ zeros f a b c d := ⟨hx,hy,e⟩
      rw [he] at hm
      exact hm
    · have he := sub.eq_singleton_of_mem h
      rw [index_single hf hc he (hi _ h),he,ncard_singleton,Nat.cast_one]
  obtain ⟨x,hx,p,hp,q,hq,pl,xq⟩ := cut_exists fin inj (not_subsingleton_iff.mp sub)
  have ax := hp.1.1.trans pl.le
  have xb := xq.le.trans hq.1.2
  have nz (v) (hv : v ∈ zeros f a b c d) : v.1 ≠ x := fun e => hx ⟨v,hv,e⟩
  have L : zeros f a x c d ⊆ zeros f a b c d :=
    fun _ h => ⟨Icc_subset_Icc le_rfl xb h.1,h.2⟩
  have R : zeros f x b c d ⊆ zeros f a b c d :=
    fun _ h => ⟨Icc_subset_Icc ax le_rfl h.1,h.2⟩
  have cl : Clear f a x c d := by
    rintro u v ⟨hu,hv,he⟩ e
    have h := Icc_subset_Icc le_rfl xb hu
    have ne : u ≠ x := nz (u,v) ⟨h,hv,e⟩
    exact hc u v ⟨h,hv,by tauto⟩ e
  have cr : Clear f x b c d := by
    rintro u v ⟨hu,hv,he⟩ e
    have h := Icc_subset_Icc ax le_rfl hu
    have ne : u ≠ x := nz (u,v) ⟨h,hv,e⟩
    exact hc u v ⟨h,hv,by tauto⟩ e
  have union : zeros f a b c d = zeros f a x c d ∪ zeros f x b c d := by
    refine Subset.antisymm (fun v hv => ?_) (union_subset L R)
    rcases le_total v.1 x with h|h
    · exact Or.inl ⟨⟨hv.1.1,h⟩,hv.2⟩
    · exact Or.inr ⟨⟨h,hv.1.2⟩,hv.2⟩
  have dis : Disjoint (zeros f a x c d) (zeros f x b c d) :=
    disjoint_left.mpr fun v hl hr => nz v (L hl) (le_antisymm hl.1.2 hr.1.1)
  rw [index_split_x ⟨ax,xb⟩ cd hf hc,union,ncard_union_eq dis (fin.subset L) (fin.subset R),
    Nat.cast_add,index_count ax cd hf cl (fin.subset L) (inj.mono L) (fun v hv => hi v (L hv)),
    index_count xb cd hf cr (fin.subset R) (inj.mono R) (fun v hv => hi v (R hv))]
termination_by (zeros f a b c d).ncard
decreasing_by
  · exact ncard_lt_ncard ((ssubset_iff_of_subset L).mpr ⟨q,hq,fun h => xq.not_ge h.1.2⟩) fin
  · exact ncard_lt_ncard ((ssubset_iff_of_subset R).mpr ⟨p,hp,fun h => pl.not_ge h.1.1⟩) fin

end
end Harborth.Transport
end
