import Published567Chart
import Published567Germs

/-! §2. Transverse coordinates are a property of the local edge images.
Recover the ordered subarcs after a change of parametrization. Each
coordinate can be reflected independently. -/
namespace Harborth.Arc.Disks
open Harborth.Upper Filter Topology
noncomputable section
variable {g f : unitInterval → Point} {c : Point}

structure Axis (g f : unitInterval → Point) (c : Point) where
  dom : Set Point
  op : IsOpen dom
  mem : c ∈ dom
  coord : Point → Point
  cont : ContinuousOn coord dom
  inj : Set.InjOn coord dom
  zero : coord c = 0
  germ : ∀ᶠ x in 𝓝 c, (x ∈ Set.range g → (coord x).2 = 0) ∧
    (x ∈ Set.range f → (coord x).1 = 0)

namespace Axis
private lemma shrink {u : unitInterval} (h : u ∈ Set.Ioo (0 : unitInterval) 1)
    {P : Point → Prop} (cg : Continuous g) (near : ∀ᶠ x in 𝓝 (g u), P x) :
    ∃ i j, u ∈ Set.Ioo i j ∧ ∀ t ∈ Set.Icc i j, P (g t) := by
  have H : {t | P (g t)} ∈ 𝓝 u := cg.continuousAt.preimage_mem_nhds near
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨_,h.1⟩ ⟨_,h.2⟩).mp H
  obtain ⟨i,ai,iu⟩ := exists_between ha
  obtain ⟨j,uj,jb⟩ := exists_between hb
  exact ⟨i,j,⟨iu,uj⟩,fun t ht => sub ⟨ai.trans_le ht.1,ht.2.trans_lt jb⟩⟩

private lemma orient {a b u : unitInterval} {F : unitInterval → ℝ} (hu : u ∈ Set.Ioo a b)
    (cont : ContinuousOn F (Set.Icc a b)) (inj : Set.InjOn F (Set.Icc a b))
    (zero : F u = 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ σ * F a < 0 ∧ 0 < σ * F b := by
  have le := (hu.1.trans hu.2).le
  have mid := Set.Ioo_subset_Icc_self hu
  rcases cont.strictMonoOn_of_injOn_Icc' le inj with mono|anti
  · have l := mono (Set.left_mem_Icc.mpr le) mid hu.1
    have h := mono mid (Set.right_mem_Icc.mpr le) hu.2
    exact ⟨1,one_ne_zero,by simpa [zero] using l,by simpa [zero] using h⟩
  · have l := anti (Set.left_mem_Icc.mpr le) mid hu.1
    have h := anti mid (Set.right_mem_Icc.mpr le) hu.2
    exact ⟨-1,by norm_num,by simpa [zero] using l,by simpa [zero] using h⟩

theorem chart (A : Axis g f c) (cg : Continuous g) (cf : Continuous f)
    (ig : Function.Injective g) (jf : Function.Injective f)
    (a : c ∈ g '' Set.Ioo 0 1) (b : c ∈ f '' Set.Ioo 0 1) : Nonempty (Chart g f c) := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  have H := (A.op.eventually_mem A.mem).and A.germ
  obtain ⟨i,j,mid,h⟩ := shrink hu cg (by rw [eu]; exact H :
    ∀ᶠ x in 𝓝 (g u), x ∈ A.dom ∧ (x ∈ Set.range g → (A.coord x).2 = 0) ∧
      (x ∈ Set.range f → (A.coord x).1 = 0))
  obtain ⟨k,l,mid',h'⟩ := shrink hv cf (by rw [ev]; exact H :
    ∀ᶠ x in 𝓝 (f v), x ∈ A.dom ∧ (x ∈ Set.range g → (A.coord x).2 = 0) ∧
      (x ∈ Set.range f → (A.coord x).1 = 0))
  have horizontal (t) (ht : t ∈ Set.Icc i j) : (A.coord (g t)).2 = 0 := (h t ht).2.1 ⟨t,rfl⟩
  have vertical (t) (ht : t ∈ Set.Icc k l) : (A.coord (f t)).1 = 0 := (h' t ht).2.2 ⟨t,rfl⟩
  obtain ⟨s,ns,si,sj⟩ := orient (F := fun t => (A.coord (g t)).1) mid
    (A.cont.comp cg.continuousOn (fun t ht => (h t ht).1)).fst
    (fun t ht w hw eq => ig (A.inj (h t ht).1 (h w hw).1
      (Prod.ext eq ((horizontal t ht).trans (horizontal w hw).symm)))) (by simp [eu,A.zero])
  obtain ⟨r,nr,rk,rl⟩ := orient (F := fun t => (A.coord (f t)).2) mid'
    (A.cont.comp cf.continuousOn (fun t ht => (h' t ht).1)).snd
    (fun t ht w hw eq => jf (A.inj (h' t ht).1 (h' w hw).1
      (Prod.ext ((vertical t ht).trans (vertical w hw).symm) eq))) (by simp [ev,A.zero])
  refine ⟨⟨i,j,k,l,A.dom,A.op,fun x => (s*(A.coord x).1,r*(A.coord x).2),
    (continuousOn_const.mul A.cont.fst).prodMk (continuousOn_const.mul A.cont.snd),?_,?_,?_,
    ⟨⟨u,mid,eu⟩,⟨v,mid',ev⟩⟩,?_,?_,?_⟩⟩
  · intro x hx y hy eq
    exact A.inj hx hy (Prod.ext (mul_left_cancel₀ ns (congrArg Prod.fst eq))
      (mul_left_cancel₀ nr (congrArg Prod.snd eq)))
  · rintro _ ⟨t,ht,rfl⟩; exact (h t ht).1
  · rintro _ ⟨t,ht,rfl⟩; exact (h' t ht).1
  · rintro _ ⟨⟨t,ht,rfl⟩,w,hw,eq⟩
    apply A.inj (h t ht).1 A.mem
    rw [A.zero]
    exact Prod.ext (eq ▸ vertical w hw) (horizontal t ht)
  · rintro _ ⟨t,ht,rfl⟩
    simpa only [vertical t ht,mul_zero] using And.intro si sj
  · rintro _ ⟨t,ht,rfl⟩
    simpa only [horizontal t ht,mul_zero] using And.intro rk rl

#print axioms chart
end Axis
end
end Harborth.Arc.Disks

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology
variable {l m n : ℕ} {D E : Ordinary l m n} {e d : Edge l m n} {c : Point}

theorem SameNear.axis (H : D.SameNear E c) (A : Axis (D.arc e) (D.arc d) c) :
    Nonempty (Axis (E.arc e) (E.arc d) c) := by
  refine ⟨⟨A.dom,A.op,A.mem,A.coord,A.cont,A.inj,A.zero,?_⟩⟩
  filter_upwards [H,A.germ] with x hx h
  exact ⟨fun a => h.1 ((hx e).mp a),fun b => h.2 ((hx d).mp b)⟩

lemma interior_time (h : c ∈ Set.range (D.arc e)) (nv : c ∉ Set.range D.pos) :
    c ∈ D.arc e '' Set.Ioo 0 1 := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨t,⟨lt_of_le_of_ne (unitInterval.nonneg _) ?_,lt_of_le_of_ne (unitInterval.le_one _) ?_⟩,rfl⟩
  · intro eq
    exact nv ⟨_,(D.start e).symm.trans (congrArg (D.arc e) eq)⟩
  · intro eq
    exact nv ⟨_,(D.finish e).symm.trans (congrArg (D.arc e) eq.symm)⟩

theorem SameNear.chart (H : D.SameNear E c) (pos : E.pos = D.pos)
    (hc : c ∈ D.meetings e d) (A : Axis (D.arc e) (D.arc d) c) :
    c ∈ E.meetings e d ∧ Nonempty (Axis (E.arc e) (E.arc d) c) ∧
      Nonempty (Chart (E.arc e) (E.arc d) c) := by
  obtain ⟨B⟩ := H.axis A
  have h := Filter.Eventually.self_of_nhds H
  have a := (h e).mpr hc.1.1
  have b := (h d).mpr hc.1.2
  have nv : c ∉ Set.range E.pos := by rw [pos]; exact hc.2
  exact ⟨⟨⟨a,b⟩,nv⟩,⟨B⟩,B.chart (E.cont _) (E.cont _) (E.simple _) (E.simple _)
    (interior_time a nv) (interior_time b nv)⟩

#print axioms SameNear.axis
#print axioms SameNear.chart
end Harborth.TripArc.Ordinary
