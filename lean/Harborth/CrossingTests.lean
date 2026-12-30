import Harborth.UpperBound.Straight
import Harborth.Drawings.Table

/-!
# Tests of the definition of a crossing
`CrossAt` holds for two crossing segments and for a line and a cubic with a common tangent. It fails for a line and a
parabola that touch, and for each touching point in local coordinates (`no_chart_touch`). Conversely, local
coordinates that send the two edges to the two axes give `Drawing.Transverse` (`transverse_of_local_charts`).
No other file uses these results.
-/
namespace Harborth.CrossingTests
open Harborth.Transport Set Topology


theorem diagonal_segments :
    CrossAt (extend (Straight.segment (0,0) (1,1)))
      (extend (Straight.segment (0,1) (1,0))) (1/2) (1/2) := by
  apply Straight.segment_cross <;> norm_num [line,Straight.directions]

-- A topological crossing can have equal tangent lines.
theorem cubic : CrossAt (fun x => (x,0)) (fun y => (y,y^3)) 0 0 := by
  refine ⟨1,one_pos,fun z => (z.1+z.2,z.2^3),by fun_prop,?_,?_,?_⟩
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ h
    have h1 : x+y = a+b := congrArg Prod.fst h
    have h2 : y^3 = b^3 := congrArg Prod.snd h
    have he : y = b := (show Odd 3 by decide).strictMono_pow.injective h2
    exact Prod.ext (by change x = a; linarith) he
  · simp
  · simp

-- In any coordinate system where the arcs lie on opposite closed sides
-- of a separating line near their meeting, a local crossing is impossible.
theorem separated {f g : ℝ → Point} {s t ρ : ℝ} (cf : Continuous f) (cg : Continuous g)
    (hρ : 0 < ρ) (sides : ∀ x ∈ around s ρ, ∀ y ∈ around t ρ, (f x).2 ≤ (g y).2) :
    ¬ CrossAt f g s t := by
  intro hc
  obtain ⟨R,rp,idx⟩ := Transport.CrossAt.localIndex hc
  obtain ⟨S,sp,k,_,inj,fx,gy⟩ := hc
  let r := min R (min S ρ)
  have hr : 0 < r := lt_min rp (lt_min sp hρ)
  have le : r ≤ R ∧ r ≤ S ∧ r ≤ ρ := by simp only [← le_min_iff]; exact le_rfl
  have hs := around_le s hr.le
  have ht := around_le t hr.le
  let F : ℝ → Point → ℂ := fun u p => coord (f p.1) - coord ((g p.2).1,(g p.2).2+u)
  have cont : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have eq {u x y : ℝ} (e : F u (x,y) = 0) : f x = ((g y).1,(g y).2+u) :=
    coord.injective (sub_eq_zero.mp e)
  have nonpos {u x y : ℝ} (hx : x ∈ around s r) (hy : y ∈ around t r) (e : F u (x,y) = 0) :
      u ≤ 0 := by
    have h := sides x (around_mono s le.2.2 hx) y (around_mono t le.2.2 hy)
    have e' : (f x).2 = (g y).2 + u := congrArg Prod.snd (eq e)
    linarith
  have clear : ∀ u ∈ Icc (0:ℝ) 1, ∀ x y, Rim (s-r) (s+r) (t-r) (t+r) x y → F u (x,y) ≠ 0 := by
    intro u hu x y rim e
    have hu0 := le_antisymm (nonpos rim.1 rim.2.1 e) hu.1
    have same : f x = g y := by simpa [hu0] using eq e
    have a := around_mono s le.2.1 rim.1
    have b := around_mono t le.2.1 rim.2.1
    have as' : s ∈ around s S := by constructor <;> linarith
    have bt : t ∈ around t S := by constructor <;> linarith
    have hxy : (x,t) = (s,y) := inj ⟨a,bt⟩ ⟨as',b⟩ ((fx x a).trans (same.trans (gy y b).symm))
    exact rim_ne_center hr rim ⟨congrArg Prod.fst hxy,(congrArg Prod.snd hxy).symm⟩
  have cz : Continuous (F 1) := by unfold F; fun_prop
  have z := index_zero hs ht cz (fun _ hx _ hy e => one_pos.not_ge (nonpos hx hy e))
  have hi := index_homotopy hs ht F cont clear
  have init : F 0 = diff f g := by funext p; simp [F,diff]
  rw [init,idx r hr le.1,z] at hi
  exact one_ne_zero hi

theorem tangent_parabola : ¬ CrossAt (fun x => (x,0)) (fun y => (y,y^2)) 0 0 := by
  apply separated (ρ := 1) (by fun_prop) (by fun_prop) one_pos
  exact fun _ _ y _ => sq_nonneg y

-- More restrictive than a segment image condition. This certifies the
-- constructed witness itself, without using any lower bound.
theorem explicit_upper (l m n : ℕ) :
    ∃ D : Drawing l m n, D.Good ∧ D.Transverse ∧ GeneralPosition D.pos ∧
      (∀ e t, D.arc e t = line (D.pos (ends e).1) (D.pos (ends e).2) t) ∧
      D.crossings = H l m n ∧ D.oddPairs = H l m n := by
  obtain ⟨f,hf,hg,h⟩ := Upper.witness l m n
  exact ⟨Straight.straight hf hg, Straight.straight_good hf hg,
    Straight.straight_transverse hf hg, ⟨hf.1,hg.1⟩,fun _ _ => rfl,
    (Straight.straight_crossings hf hg).trans h,(Straight.straight_odd hf hg).trans h⟩

theorem nonempty_positive : ∃ D : Drawing 3 3 3, D.Good ∧ D.Transverse ∧
    D.crossings = 15 ∧ D.oddPairs = 15 ∧ D.table.crossings = 15 := by
  obtain ⟨D,good,trans,_,_,h,o⟩ := explicit_upper 3 3 3
  have val : H 3 3 3 = 15 := by decide
  exact ⟨D,good,trans,h.trans val,o.trans val,(D.table_odd trans).trans (o.trans val)⟩

/-- Exclude a one-sided touch in any local plane coordinates. For example,
straighten the first arc, and take the second on the closed upper side. -/
theorem no_chart_touch {f g : ℝ → Point} {s t ρ : ℝ}
    (k : OpenPartialHomeomorph Point Point) (hs : f s ∈ k.source) (hρ : 0 < ρ)
    (side : ∀ x ∈ around s ρ, ∀ y ∈ around t ρ, (k (f x)).2 ≤ (k (g y)).2) :
    ¬ CrossAt f g s t := by
  rintro ⟨R,hR,h,hc,hi,u,v⟩
  have mem : h (s,t) ∈ k.source := by rw [u s (by constructor <;> linarith)]; exact hs
  obtain ⟨ε,hε,B⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds
    (k.open_source.mem_nhds mem))
  let r := min (min R ρ) (ε/2)
  have rp : 0 < r := lt_min (lt_min hR hρ) (half_pos hε)
  have le : (r ≤ R ∧ r ≤ ρ) ∧ r ≤ ε/2 := by simp only [← le_min_iff]; exact le_rfl
  let A := around s r ×ˢ around t r
  have box : MapsTo h A k.source := by
    intro z hz
    apply B
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> apply abs_lt.mpr <;> constructor <;> linarith [le.2]
  let C : Point → Point := fun z => (clip (s-r) (s+r) z.1,clip (t-r) (t+r) z.2)
  have cc : Continuous C := by unfold C; fun_prop
  have cm (z : Point) : C z ∈ A :=
    ⟨clip_mem (around_le s rp.le) _,clip_mem (around_le t rp.le) _⟩
  have ce (z : Point) (hz : z ∈ A) : C z = z := Prod.ext (clip_eq hz.1) (clip_eq hz.2)
  have sub : A ⊆ around s R ×ˢ around t R :=
    fun _ z => ⟨around_mono s le.1.1 z.1,around_mono t le.1.1 z.2⟩
  let J := fun z => k (h (C z))
  have jc : Continuous J :=
    k.continuousOn.comp_continuous (hc.comp cc) (fun z => box (cm z))
  have ji : InjOn J A := by
    intro z hz w hw eq
    have e := hi (sub (cm z)) (sub (cm w)) (k.injOn (box (cm z)) (box (cm w)) eq)
    rwa [ce z hz,ce w hw] at e
  have cross : CrossAt (fun x => J (x,t)) (fun y => J (s,y)) s t :=
    ⟨r,rp,J,jc,ji,fun _ _ => rfl,fun _ _ => rfl⟩
  refine separated (jc.comp (continuous_id.prodMk continuous_const))
    (jc.comp (continuous_const.prodMk continuous_id)) rp ?_ cross
  intro x hx y hy
  change (k (h (C (x,t)))).2 ≤ (k (h (C (s,y)))).2
  rw [ce (x,t) ⟨hx,by constructor <;> linarith⟩,ce (s,y) ⟨by constructor <;> linarith,hy⟩,
    u x (around_mono s le.1.1 hx),v y (around_mono t le.1.1 hy)]
  exact side x (around_mono s le.1.2 hx) y (around_mono t le.1.2 hy)

#print axioms no_chart_touch
#print axioms nonempty_positive


/-- An ordinary local chart taking the two arcs into coordinate lines
suffices, without specifying the speed or orientation of either arc. -/
theorem chart {f g : ℝ → Point} {s t S T : ℝ}
    (p : 0 < S) (q : 0 < T) (cf : Continuous f) (cg : Continuous g)
    (injf : InjOn f (around s S)) (injg : InjOn g (around t T))
    (meet : f s = g t) (k : OpenPartialHomeomorph Point Point)
    (hf : ∀ x ∈ around s S, f x ∈ k.source ∧ (k (f x)).2 = 0)
    (hg : ∀ y ∈ around t T, g y ∈ k.source ∧ (k (g y)).1 = 0) :
    CrossAt f g s t := by
  have hs : s ∈ around s S := by constructor <;> linarith
  have ht : t ∈ around t T := by constructor <;> linarith
  let P : Point → Point := fun z => ((k (f z.1)).1,(k (g z.2)).2)
  have ctr : P (s,t) = k (f s) := by simp [P,meet]
  have cp : ContinuousAt P (s,t) := by
    have a := k.continuousAt (hf s hs).1
    have b := k.continuousAt (hg t ht).1
    exact (a.comp (x := (s,t)) (cf.comp continuous_fst).continuousAt).fst.prodMk
      (b.comp (x := (s,t)) (cg.comp continuous_snd).continuousAt).snd
  have mem : P (s,t) ∈ k.target := ctr.symm ▸ k.map_source (hf s hs).1
  obtain ⟨ε,hε,B⟩ := Metric.mem_nhds_iff.mp (cp.preimage_mem_nhds (k.open_target.mem_nhds mem))
  let r := min (min S T) (ε/2)
  have rp : 0 < r := lt_min (lt_min p q) (half_pos hε)
  have le : (r ≤ S ∧ r ≤ T) ∧ r ≤ ε/2 := by simp only [← le_min_iff]; exact le_rfl
  let A := around s r ×ˢ around t r
  have box : MapsTo P A k.target := by
    intro z hz
    apply B
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> apply abs_lt.mpr <;> constructor <;> linarith [le.2]
  let C : Point → Point := fun z => (clip (s-r) (s+r) z.1,clip (t-r) (t+r) z.2)
  have cc : Continuous C := by unfold C; fun_prop
  have cm (z : Point) : C z ∈ A :=
    ⟨clip_mem (around_le s rp.le) _,clip_mem (around_le t rp.le) _⟩
  have ce (z : Point) (hz : z ∈ A) : C z = z := Prod.ext (clip_eq hz.1) (clip_eq hz.2)
  have pa (z : Point) (hz : z ∈ A) := hf z.1 (around_mono s le.1.1 hz.1)
  have pb (z : Point) (hz : z ∈ A) := hg z.2 (around_mono t le.1.2 hz.2)
  have cp' : Continuous (fun z => P (C z)) := by
    have u : Continuous (fun z => k (f (C z).1)) :=
      k.continuousOn.comp_continuous (cf.comp cc.fst) (fun z => (pa _ (cm z)).1)
    have v : Continuous (fun z => k (g (C z).2)) :=
      k.continuousOn.comp_continuous (cg.comp cc.snd) (fun z => (pb _ (cm z)).1)
    exact u.fst.prodMk v.snd
  refine ⟨r,rp,fun z => k.symm (P (C z)),k.continuousOn_symm.comp_continuous cp'
    (fun z => box (cm z)),?_,?_,?_⟩
  · intro z hz w hw eq
    have eq' := k.symm.injOn (box (cm z)) (box (cm w)) eq
    rw [ce z hz,ce w hw] at eq'
    have a1 := congrArg Prod.fst eq'
    have a2 := congrArg Prod.snd eq'
    exact Prod.ext (injf (around_mono s le.1.1 hz.1) (around_mono s le.1.1 hw.1)
      (k.injOn (pa z hz).1 (pa w hw).1
        (Prod.ext a1 ((pa z hz).2.trans (pa w hw).2.symm))))
      (injg (around_mono t le.1.2 hz.2) (around_mono t le.1.2 hw.2)
      (k.injOn (pb z hz).1 (pb w hw).1
        (Prod.ext ((pb z hz).2.trans (pb w hw).2.symm) a2)))
  · intro x hx
    have hz : (x,t) ∈ A := ⟨hx,by constructor <;> linarith⟩
    have ax : P (x,t) = k (f x) :=
      Prod.ext rfl ((show (k (g t)).2 = 0 by rw [← meet]; exact (hf s hs).2).trans (pa _ hz).2.symm)
    change k.symm (P (C (x,t))) = f x
    rw [ce _ hz,ax,k.left_inv (hf x (around_mono s le.1.1 hx)).1]
  · intro y hy
    have hz : (s,y) ∈ A := ⟨by constructor <;> linarith,hy⟩
    have ay : P (s,y) = k (g y) :=
      Prod.ext ((show (k (f s)).1 = 0 by rw [meet]; exact (hg t ht).2).trans (pb _ hz).2.symm) rfl
    change k.symm (P (C (s,y))) = g y
    rw [ce _ hz,ay,k.left_inv (hg y (around_mono t le.1.2 hy)).1]

#print axioms chart

variable {l m n : ℕ} (D : Drawing l m n)

-- A condition only on the point sets of arcs, with no parameter data.
def LocalCrosses : Prop :=
  ∀ e d, e ≠ d → ∀ p ∈ D.meetings e d, ∃ k : OpenPartialHomeomorph Point Point,
    p ∈ k.source ∧ (∀ q ∈ k.source, q ∈ range (D.arc e) → (k q).2 = 0) ∧
    (∀ q ∈ k.source, q ∈ range (D.arc d) → (k q).1 = 0)

lemma choose_radius {e : Edge l m n} {s : unitInterval} (nv : D.arc e s ∉ range D.pos)
    {U : Set Point} (op : IsOpen U) (hs : D.arc e s ∈ U) :
    ∃ a : ℝ, 0 < a ∧ InjOn (D.path e) (around s a) ∧ MapsTo (D.path e) (around s a) U := by
  have p : 0 < (s : ℝ) := by
    apply lt_of_le_of_ne s.property.1
    intro h
    rw [show s = 0 from Subtype.ext h.symm,D.start] at nv
    exact nv (mem_range_self _)
  have q : (s : ℝ) < 1 := by
    apply lt_of_le_of_ne s.property.2
    intro h
    rw [show s = 1 from Subtype.ext h,D.finish] at nv
    exact nv (mem_range_self _)
  have u : D.path e s ∈ U := by rw [Drawing.path,extend_val]; exact hs
  have m : Icc (0:ℝ) 1 ∩ D.path e ⁻¹' U ∈ 𝓝 (s:ℝ) :=
    Filter.inter_mem (Icc_mem_nhds p q) ((D.path_cont e).continuousAt.preimage_mem_nhds
      (op.mem_nhds u))
  obtain ⟨a,ha,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  rw [Real.closedBall_eq_Icc] at sub
  exact ⟨a,ha,(extend_inj (D.simple e)).mono (fun _ h => (sub h).1),fun _ h => (sub h).2⟩

theorem transverse_of_local_charts (h : LocalCrosses D) : D.Transverse := by
  intro e d ne s t eq nv
  obtain ⟨k,mem,h1,h2⟩ := h e d ne _ ⟨⟨⟨s,rfl⟩,⟨t,eq.symm⟩⟩,nv⟩
  obtain ⟨a,p,ie,me⟩ := choose_radius D nv k.open_source mem
  rw [eq] at nv mem
  obtain ⟨b,q,id',md⟩ := choose_radius D nv k.open_source mem
  exact chart p q (D.path_cont e) (D.path_cont d) ie id'
    ((extend_val _ s).trans (eq.trans (extend_val _ t).symm)) k
    (fun x hx => ⟨me hx,h1 _ (me hx) (D.path_mem e x)⟩)
    (fun y hy => ⟨md hy,h2 _ (md hy) (D.path_mem d y)⟩)

#print axioms transverse_of_local_charts
end Harborth.CrossingTests
