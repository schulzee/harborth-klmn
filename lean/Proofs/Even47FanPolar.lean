import Even47BandAttach

/-! Polar coordinates for local changes of the ordered rays at a C-vertex. -/
namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Real
noncomputable section

def cp (x : Point) : ℂ := ⟨x.1,x.2⟩
def rad (x : Point) := ‖cp x‖
def heading (x : Point) := (cp x).arg
def polar (s θ : ℝ) : Point := (s*cos θ,s*sin θ)

@[fun_prop] lemma cp_cont : Continuous cp := by
  exact Complex.continuous_ofReal.comp continuous_fst |>.add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const) |>.congr
      fun x => by change ((x.1:ℂ)+x.2*Complex.I) = cp x; apply Complex.ext <;> simp [cp]
@[fun_prop] lemma rad_cont : Continuous rad := cp_cont.norm

lemma cp_polar (s θ : ℝ) : cp (polar s θ) = (s:ℂ)*Complex.exp (θ*Complex.I) := by
  apply Complex.ext <;> simp [polar,cp]

lemma rad_polar (s θ : ℝ) (h : 0 ≤ s) : rad (polar s θ) = s := by
  simp [rad,cp_polar,abs_of_nonneg h]

lemma polar_back (x : Point) : polar (rad x) (heading x) = x := by
  have h := cp_polar (rad x) (heading x)
  unfold rad heading at h
  rw [Complex.norm_mul_exp_arg_mul_I] at h
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

lemma rad_zero (x : Point) : rad x = 0 ↔ x = 0 := by
  simp [rad,cp,Complex.ext_iff,Prod.ext_iff]

lemma rad_pos {x : Point} (h : x ≠ 0) : 0 < rad x :=
  (norm_nonneg _).lt_of_ne (Ne.symm (mt (rad_zero x).mp h))

lemma polar_scale (s t θ : ℝ) : polar (s*t) θ = s • polar t θ := by
  ext <;> simp [polar,mul_assoc]

lemma polar_away {s : ℝ} (h : 0 < s) {a b : ℝ} (ab : a < b) (diff : b < a + 2*π) :
    polar s a ≠ polar s b := by
  intro e
  have f := congrArg cp e
  rw [cp_polar,cp_polar] at f
  have g := mul_left_cancel₀ (show (s:ℂ) ≠ 0 by exact_mod_cast h.ne') f
  have k : Circle.exp a = Circle.exp b := by
    apply Subtype.ext
    exact g
  exact ab.ne (Circle.exp_injOn_Icc (a:=a) (b:=b) (by linarith)
    (Set.left_mem_Icc.mpr ab.le) (Set.right_mem_Icc.mpr ab.le) k)

lemma polar_wrap (s θ : ℝ) : polar s (θ-2*π) = polar s θ := by
  simp [polar]

variable {l m : ℕ}

def dir (L : Layout l m) (p : Port l m) : Point :=
  (L.slot p,if L.top p then 1 else -1)

def aim (L : Layout l m) (p : Port l m) :=
  if L.top p then π/2 - arctan (L.slot p) else arctan (L.slot p) - π/2

lemma aim_formula (L : Layout l m) (p : Port l m) (s : ℝ) :
    polar s (aim L p) = (s*cos (arctan (L.slot p))) • dir L p := by
  have h := tan_arctan (L.slot p)
  rw [tan_eq_sin_div_cos,div_eq_iff (cos_arctan_pos _).ne'] at h
  by_cases k : L.top p <;>
    ext <;> simp [polar,aim,dir,k,cos_sub,sin_sub,h] <;> ring

lemma aim_order (L : Layout l m) {p q : Port l m} (h : L.rot p < L.rot q) :
    aim L q < aim L p ∧ aim L p < aim L q + 2*π := by
  have aux (x : ℕ) := And.intro (arctan_lt_pi_div_two (x:ℝ)) (neg_pi_div_two_lt_arctan (x:ℝ))
  have a := aux (L.slot p)
  have b := aux (L.slot q)
  have tp := L.top_iff p
  have tq := L.top_iff q
  have lt := L.rot_lt q
  unfold aim
  by_cases hp : L.top p <;> by_cases hq : L.top q <;> simp only [hp,hq,if_true,if_false]
  · have k := arctan_strictMono (show (L.slot p:ℝ) < L.slot q by
      simp [Layout.slot,hp,hq,h])
    constructor <;> linarith
  · constructor <;> linarith
  · exact False.elim (hp (tp.mpr (h.trans (tq.mp hq))))
  have k := arctan_strictMono (show (L.slot q:ℝ) < L.slot p by
    exact_mod_cast (show L.slot q < L.slot p by simp [Layout.slot,hp,hq]; omega))
  constructor <;> linarith

#print axioms aim_order


def Ranked (d : Port l m → Point) (o : Order l m) :=
  ∀ p q, o p < o q ↔ heading (d q) < heading (d p)

lemma ranking (d : Port l m → Point) (inj : Function.Injective (heading ∘ d)) :
    ∃ o, Ranked d o := by
  classical
  let f := fun p => -heading (d p)
  have hf : Function.Injective f := fun _ _ h => inj (neg_injective h)
  let T := Finset.univ.image f
  have card : T.card = l+m := by simp [T,Finset.card_image_of_injective _ hf,Port]
  let e := T.orderIsoOfFin card
  let k : Port l m → T := fun p => ⟨f p,Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  have bi : Function.Bijective k := by
    refine ⟨fun _ _ h => hf (congrArg Subtype.val h),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p,rfl⟩
  refine ⟨(Equiv.ofBijective k bi).trans e.symm.toEquiv,?_⟩
  intro p q
  change e.symm (k p) < e.symm (k q) ↔ _
  rw [e.symm.lt_iff_lt]
  change -heading (d p) < -heading (d q) ↔ _
  exact neg_lt_neg_iff

def unwrap (L : Layout l m) (d : Port l m → Point) (p : Port l m) :=
  if (L.o p).val < L.i then heading (d p) - 2*π else heading (d p)

lemma unwrap_order {L : Layout l m} {d : Port l m → Point} (rank : Ranked d L.o)
    {p q : Port l m} (h : L.rot p < L.rot q) :
    unwrap L d q < unwrap L d p ∧ unwrap L d p < unwrap L d q + 2*π := by
  have a : heading (d p) < heading (d q) + 2*π := Complex.arg_lt_arg_add_two_pi .. 
  have b : heading (d q) < heading (d p) + 2*π := Complex.arg_lt_arg_add_two_pi ..
  have hi := L.last
  unfold Layout.rot at h
  unfold unwrap
  split_ifs at h ⊢
  all_goals first
    | exact False.elim (by omega)
    | have k := (rank p q).mp (by omega); constructor <;> linarith
    | have k := (rank q p).mp (by omega); constructor <;> linarith

def turn (L : Layout l m) (d : Port l m → Point) (p : Port l m) (s : ℝ) :=
  (1-s)*aim L p + s*unwrap L d p

lemma turn_injective {L : Layout l m} {d : Port l m → Point} (rank : Ranked d L.o)
    {s r : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r) :
    Function.Injective (fun p => polar r (turn L d p s)) := by
  have step {p q} (h : L.rot p < L.rot q) : polar r (turn L d p s) ≠ polar r (turn L d q s) := by
    have gap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < (1-s)*a+s*b := by
      rcases hs.2.eq_or_lt with e|e
      · subst s; simpa
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) ha) (mul_nonneg hs.1 hb.le)
    obtain ⟨a,b⟩ := aim_order L h
    obtain ⟨c,e⟩ := unwrap_order rank h
    apply Ne.symm
    apply polar_away hr
    · unfold turn
      linarith only [gap _ _ (sub_pos.mpr a) (sub_pos.mpr c)]
    unfold turn
    linarith only [gap _ _ (sub_pos.mpr b) (sub_pos.mpr e)]
  intro p q eq
  rcases lt_trichotomy (L.rot p) (L.rot q) with h|h|h
  · exact (step h eq).elim
  · exact L.rot_inj h
  exact (step h eq.symm).elim

#print axioms ranking
#print axioms turn_injective
end
end Harborth.Even47.Fan
