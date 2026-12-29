import TripStarsDefs
namespace Harborth.TripArc.Dart
open Harborth.Upper
open scoped Classical
noncomputable section
variable {l m n : ℕ}

abbrev H (l m n : ℕ) := {p : V l m n × V l m n // color p.1 ≠ color p.2}
def src (e : H l m n) := e.val.1
def dst (e : H l m n) := e.val.2
def flip (e : H l m n) : H l m n := ⟨(dst e,src e),e.property.symm⟩
@[simp] theorem src_flip (e : H l m n) : src (flip e) = dst e := rfl
@[simp] theorem dst_flip (e : H l m n) : dst (flip e) = src e := rfl
@[simp] theorem flip_flip (e : H l m n) : flip (flip e) = e := rfl

theorem ne (e : H l m n) : src e ≠ dst e := fun h => e.property (congrArg color h)
theorem endpoints_exist (e : H l m n) :
    ∃ d : Edge l m n, ends d = e.val ∨ ends d = (dst e,src e) := by
  obtain ⟨⟨a,b⟩,h⟩ := e
  rcases a with i|j|k <;> rcases b with u|v|w
  · exact (h rfl).elim
  · exact ⟨.inl (i,v),.inl rfl⟩
  · exact ⟨.inr (.inr (w,i)),.inr rfl⟩
  · exact ⟨.inl (u,j),.inr rfl⟩
  · exact (h rfl).elim
  · exact ⟨.inr (.inl (j,w)),.inl rfl⟩
  · exact ⟨.inr (.inr (k,u)),.inl rfl⟩
  · exact ⟨.inr (.inl (v,k)),.inr rfl⟩
  · exact (h rfl).elim

def edge (e : H l m n) := (endpoints_exist e).choose
theorem ends_edge (e : H l m n) :
    ends (edge e) = (src e,dst e) ∨ ends (edge e) = (dst e,src e) :=
  (endpoints_exist e).choose_spec

theorem unique {e d : Edge l m n} (h : ends e = ends d ∨ ends e = (ends d).swap) : e = d := by
  rcases e with ⟨i,j⟩|⟨j,k⟩|⟨k,i⟩ <;> rcases d with ⟨u,v⟩|⟨v,w⟩|⟨w,u⟩ <;>
    simp_all [ends]

@[simp] theorem edge_flip (e : H l m n) : edge (flip e) = edge e := by
  apply unique
  rcases ends_edge (flip e) with x|x <;> rcases ends_edge e with y|y <;>
    rw [x,y] <;> simp

def forward (e : Edge l m n) : H l m n := ⟨ends e,edge_color e⟩
@[simp] theorem edge_forward (e : Edge l m n) : edge (forward e) = e :=
  unique (ends_edge _)

theorem edge_ne {e d : H l m n} (h : src e = src d) (k : dst e ≠ dst d) : edge e ≠ edge d := by
  intro eq
  have t := congrArg ends eq
  rcases ends_edge e with u|u <;> rcases ends_edge d with v|v <;>
    rw [u,v] at t <;> simp [h,k,ne d] at t

theorem separate {e d : H l m n} (a : src e ≠ src d) (b : src e ≠ dst d)
    (c : dst e ≠ src d) (f : dst e ≠ dst d) : Separate (edge e) (edge d) := by
  rcases ends_edge e with u|u <;> rcases ends_edge d with v|v <;>
    simp [Separate,u,v,a,b,c,f]

theorem share {e d : H l m n} (a : src e = src d) : ¬ Separate (edge e) (edge d) := by
  rcases ends_edge e with u|u <;> rcases ends_edge d with v|v <;>
    simp [Separate,u,v,a]

def mid (u : unitInterval) : unitInterval :=
  ⟨u.val / 2,by constructor <;> linarith [u.property.1,u.property.2]⟩

def param (e : H l m n) (u : unitInterval) :=
  if (ends (edge e)).1 = src e then mid u else unitInterval.symm (mid u)

def half (D : Drawing l m n) (e : H l m n) (u : unitInterval) := D.arc (edge e) (param e u)
variable (D : Drawing l m n)

theorem cont (e : H l m n) : Continuous (half D e) := by
  have c : Continuous mid := Continuous.subtype_mk (by fun_prop) _
  apply (D.cont _).comp (show Continuous (param e) from ?_)
  unfold param
  split_ifs <;> first | exact c | exact unitInterval.continuous_symm.comp c

theorem start (e : H l m n) : half D e 0 = D.pos (src e) := by
  have z : mid 0 = 0 := by ext; simp [mid]
  rcases ends_edge e with h|h <;> simp [half,param,h, (ne e).symm,z,D.start,D.finish]

theorem finish (e : H l m n) : half D e 1 = D.arc (edge e) (mid 1) := by
  have z : unitInterval.symm (mid 1) = mid 1 := by
    apply Subtype.ext
    change 1 - (1:ℝ)/2 = 1/2
    norm_num
  simp [half,param,z]

theorem half_vertex (e : H l m n) (v : V l m n) (t : unitInterval)
    (h : half D e t = D.pos v) : v = src e ∧ t = 0 := by
  have right : mid t ≠ 1 := by
    intro e
    have a := congrArg Subtype.val e
    change (t:ℝ)/2 = 1 at a
    linarith [t.property.2]
  have left : mid t = 0 → t = 0 := by
    intro e
    have a := congrArg Subtype.val e
    apply Subtype.ext
    change (t:ℝ)/2 = 0 at a
    change (t:ℝ) = 0
    linarith
  have mem : D.pos v ∈ Set.range (D.arc (edge e)) := ⟨param e t,h⟩
  have cases' : v = (ends (edge e)).1 ∨ v = (ends (edge e)).2 := by
    by_contra! bad
    exact D.noVertex _ _ bad.1 bad.2 mem
  unfold half param at h
  rcases ends_edge e with u|u
  · rw [u] at cases' h
    simp only [if_true] at h
    rcases cases' with rfl|rfl
    · exact ⟨rfl, left (D.simple _ (h.trans ((D.start _).trans (congrArg D.pos (congrArg Prod.fst u))).symm))⟩
    · exact (right (D.simple _ (h.trans ((D.finish _).trans (congrArg D.pos (congrArg Prod.snd u))).symm))).elim
  · rw [u] at cases' h
    rw [if_neg (ne e).symm] at h
    rcases cases' with rfl|rfl
    · have a := D.simple _ (h.trans ((D.start _).trans (congrArg D.pos (congrArg Prod.fst u))).symm)
      exact (right (unitInterval.symm_bijective.injective (a.trans unitInterval.symm_one.symm))).elim
    · have a := D.simple _ (h.trans ((D.finish _).trans (congrArg D.pos (congrArg Prod.snd u))).symm)
      exact ⟨rfl,left (unitInterval.symm_bijective.injective (a.trans unitInterval.symm_zero.symm))⟩

theorem contact {e d : H l m n} (diff : edge e ≠ edge d) (h : ¬ Separate (edge e) (edge d))
    {t u : unitInterval} (eq : half D e t = half D d u) :
    src e = src d ∧ t = 0 ∧ u = 0 := by
  have inc := D.incident _ _ diff h _ ⟨param e t,rfl⟩ ⟨param d u,eq.symm⟩
  change half D e t = _ ∨ half D e t = _ at inc
  rcases inc with z|z <;> exact
    ⟨(half_vertex D e _ _ z).1.symm.trans (half_vertex D d _ _ (eq.symm.trans z)).1,
      (half_vertex D e _ _ z).2,(half_vertex D d _ _ (eq.symm.trans z)).2⟩

#print axioms contact
end
end Harborth.TripArc.Dart
