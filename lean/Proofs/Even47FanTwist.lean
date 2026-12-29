import Even47FanSpokes

namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
noncomputable section
variable {l m n : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}

structure Twist (D : Drawing l m n) (L : Fin n → Layout l m) where
  d : Fin n → Port l m → Point
  R : Fin n → ℝ
  disks : Disks D d R
  rank : ∀ v, Ranked (d v) (L v).o

namespace Twist
variable (T : Twist D L) {e f : Edge l m n} {x y : Point} {v : Fin n}

def applyRay (v : Fin n) (p : Port l m) (x : Point) :=
  if rad (x-center D v) ≤ T.R v then spin (L v) (T.d v) p (center D v) (T.R v) x else x

def move : Edge l m n → Point → Point
  | .inl _ => id
  | .inr (.inl (b,k)) => T.applyRay k (.inr b)
  | .inr (.inr (k,a)) => T.applyRay k (.inl a)

lemma move_old (p : Port l m) (v : Fin n) : T.move (oldStar p v) = T.applyRay v p := by
  cases p <;> rfl

lemma move_cont (e : Edge l m n) : Continuous (fun t => T.move e (D.arc e t)) := by
  have ray (p : Port l m) (v : Fin n) :
      Continuous (fun t => T.move (oldStar p v) (D.arc (oldStar p v) t)) := by
    rw [T.move_old]
    unfold applyRay
    apply Continuous.if_le
    · exact (spin_cont ..).comp (D.cont _)
    · exact D.cont _
    · exact rad_cont.comp ((D.cont _).sub continuous_const)
    · exact continuous_const
    · intro t h
      exact spin_boundary _ _ _ (T.disks.ray v p _ h.le ⟨t,rfl⟩) (T.disks.pos v) h
  rcases e with ij|⟨b,k⟩|⟨k,a⟩
  · exact D.cont (.inl ij)
  · exact ray (.inr b) k
  exact ray (.inl a) k

lemma changed {e : Edge l m n} (ne : T.move e x ≠ x) :
    ∃ v p, e = oldStar p v ∧ rad (x-center D v) ≤ T.R v ∧
      rad (T.move e x-center D v) = rad (x-center D v) := by
  have aux (v) (p) (h : T.move (oldStar p v) x ≠ x) :
      rad (x-center D v) ≤ T.R v ∧ rad (T.move (oldStar p v) x-center D v) = rad (x-center D v) := by
    rw [T.move_old] at h ⊢
    unfold applyRay at h ⊢
    split at h
    · next t => rw [if_pos t,spin_rad]; exact ⟨t,rfl⟩
    exact (h rfl).elim
  rcases e with ij|⟨b,k⟩|⟨k,a⟩
  · exact (ne rfl).elim
  · exact ⟨k,.inr b,rfl,aux k (.inr b) ne⟩
  exact ⟨k,.inl a,rfl,aux k (.inl a) ne⟩

lemma inside (h : rad (T.move e x-center D v) ≤ T.R v) :
    rad (x-center D v) ≤ T.R v := by
  by_cases k : T.move e x = x
  · rwa [k] at h
  obtain ⟨w,p,_,s,t⟩ := T.changed k
  obtain rfl := T.disks.apart v w _ h (t.le.trans s)
  exact s

lemma fix (e : Edge l m n) (i : Upper.V l m n) : T.move e (D.pos i) = D.pos i := by
  by_contra h
  obtain ⟨v,p,_,s,t⟩ := T.changed h
  have k : D.pos i = center D v := congrArg D.pos (T.disks.single v i s)
  rw [← k,sub_self,(rad_zero _).mpr rfl] at t
  exact h (sub_eq_zero.mp ((rad_zero _).mp t))

lemma fixed_contact (ne : e ≠ f) (a : x ∈ Set.range (D.arc e)) (b : x ∈ Set.range (D.arc f)) :
    T.move e x = x := by
  by_contra h
  obtain ⟨v,p,rfl,s,_⟩ := T.changed h
  obtain ⟨q,rfl⟩ := T.disks.own v _ _ s b
  have eq := same_center a b (fun eq => ne (congrArg (fun p => oldStar p v) eq))
  rw [eq] at h
  exact h (T.fix _ _)

lemma moved_collision (a : x ∈ Set.range (D.arc e)) (b : y ∈ Set.range (D.arc f))
    (eq : T.move e x = T.move f y) (h : T.move e x ≠ x) : x = y ∧ e = f := by
  obtain ⟨v,p,rfl,s,t⟩ := T.changed h
  have k := T.inside (v:=v) (e:=f) (x:=y) (by rw [← eq,t]; exact s)
  obtain ⟨q,rfl⟩ := T.disks.own v _ _ k b
  rw [T.move_old,T.move_old] at eq
  unfold applyRay at eq
  rw [if_pos s,if_pos k] at eq
  obtain ⟨u,j|j⟩ := spin_collision (T.rank v) (T.disks.pos v)
    (T.disks.ray v p _ s a) (T.disks.ray v q _ k b) s eq
  · exact ⟨u,by rw [j]⟩
  rw [j] at h
  exact (h (T.fix _ _)).elim

lemma injective (e : Edge l m n) : Function.Injective (fun t => T.move e (D.arc e t)) := by
  intro s t h
  apply D.simple e
  by_cases a : T.move e (D.arc e s) = D.arc e s
  · by_cases b : T.move e (D.arc e t) = D.arc e t
    · exact a.symm.trans (h.trans b)
    exact (T.moved_collision ⟨t,rfl⟩ ⟨s,rfl⟩ h.symm b).1.symm
  exact (T.moved_collision ⟨s,rfl⟩ ⟨t,rfl⟩ h a).1

def image (e : Edge l m n) := Set.range (fun t => T.move e (D.arc e t))

lemma contact (ne : e ≠ f) : x ∈ T.image e ∧ x ∈ T.image f ↔
    x ∈ Set.range (D.arc e) ∧ x ∈ Set.range (D.arc f) := by
  constructor
  · rintro ⟨⟨s,rfl⟩,⟨t,h⟩⟩
    have a : T.move e (D.arc e s) = D.arc e s :=
      by_contra fun k => ne (T.moved_collision ⟨s,rfl⟩ ⟨t,rfl⟩ h.symm k).2
    have b : T.move f (D.arc f t) = D.arc f t :=
      by_contra fun k => ne.symm (T.moved_collision ⟨t,rfl⟩ ⟨s,rfl⟩ h k).2
    exact ⟨⟨s,a.symm⟩,⟨t,b.symm.trans h⟩⟩
  rintro ⟨⟨s,rfl⟩,⟨t,h⟩⟩
  exact ⟨⟨s,T.fixed_contact ne ⟨s,rfl⟩ ⟨t,h⟩⟩,
    ⟨t,(T.fixed_contact ne.symm ⟨t,rfl⟩ ⟨s,h.symm⟩).trans h⟩⟩

#print axioms contact


lemma outside (h : ∀ v, T.R v < rad (x-center D v)) :
    ∀ᶠ z in 𝓝 x, ∀ e, z ∈ T.image e ↔ z ∈ Set.range (D.arc e) := by
  have near (v) : ∀ᶠ z in 𝓝 x, T.R v < rad (z-center D v) :=
    (isOpen_lt continuous_const (show Continuous (fun z => rad (z-center D v)) by fun_prop)).eventually_mem (h v)
  filter_upwards [eventually_all.mpr near] with z hz i
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨t,Eq.symm (by_contra fun k => ?_)⟩
    obtain ⟨v,_,_,a,b⟩ := T.changed k
    exact (hz v).not_ge (b.le.trans a)
  rintro ⟨t,rfl⟩
  refine ⟨t,by_contra fun k => ?_⟩
  obtain ⟨v,_,_,a,_⟩ := T.changed k
  exact (hz v).not_ge a

lemma far_meet (ne : e ≠ f) (m : x ∈ D.asOrdinary.meetings e f) :
    ∀ v, T.R v < rad (x-center D v) := by
  intro v
  by_contra! a
  obtain ⟨p,rfl⟩ := T.disks.own v _ _ a m.1.1
  obtain ⟨q,rfl⟩ := T.disks.own v _ _ a m.1.2
  exact m.2 ⟨cVertex v,(same_center (D:=D) (p:=p) (q:=q) (v:=v) m.1.1 m.1.2
    (by rintro rfl; exact ne rfl)).symm⟩

lemma images :
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ (∀ e, Set.range (E.arc e) = T.image e) ∧
      ∀ i j, i ≠ j → E.meetings i j = D.asOrdinary.meetings i j := by
  have p (e) : Harborth.EvenStage.RealTierGeometry.Collar.Arc
      (D.pos (Upper.ends e).1) (D.pos (Upper.ends e).2) (T.image e) := by
    have a : T.move e (D.arc e 0) = D.pos (Upper.ends e).1 := by rw [D.start,T.fix]
    have b : T.move e (D.arc e 1) = D.pos (Upper.ends e).2 := by rw [D.finish,T.fix]
    exact ⟨⟨⟨fun t => T.move e (D.arc e t),T.move_cont e⟩,a,b⟩,T.injective e,rfl⟩
  have av (e i) (h : D.pos i ∈ T.image e) : D.pos i ∈ Set.range (D.arc e) := by
    obtain ⟨t,eq⟩ := h
    refine ⟨t,?_⟩
    by_cases k : T.move e (D.arc e t) = D.arc e t
    · exact k.symm.trans eq
    obtain ⟨v,p,_,a,b⟩ := T.changed k
    have u := T.disks.single v i (show rad (D.pos i - center D v) ≤ T.R v by rw [← eq,b]; exact a)
    have e' : D.pos i = center D v := congrArg D.pos u
    dsimp only at eq
    rw [eq,e',sub_self,(rad_zero _).mpr rfl] at b
    exact (sub_eq_zero.mp ((rad_zero _).mp b.symm)).trans e'.symm
  obtain ⟨E,pos,im,h,_⟩ := D.asOrdinary.assemble T.image (Equiv.refl _) p (fun _ => rfl) av
    (fun _ _ ne _ => T.contact ne)
  exact ⟨E,pos,im,fun i j ne => by simpa using h i j ne⟩

theorem guided (v : Fin n) (p : Port l m) :
    ∀ᶠ x in 𝓝 (center D v), x ∈ T.image (oldStar p v) → On (center D v) (dir (L v) p) x := by
  filter_upwards [disk_near (center D v) (half_pos (T.disks.pos v))] with x h hx
  obtain ⟨t,rfl⟩ := hx
  have a := T.inside (e:=oldStar p v) (v:=v) (x:=D.arc _ t)
    (h.le.trans (half_le_self (T.disks.pos v).le))
  rw [T.move_old] at h ⊢
  unfold applyRay at h ⊢
  simp only [if_pos a] at h ⊢
  rw [spin_rad] at h
  exact spin_inner _ _ _ (T.disks.pos v) h.le

#print axioms images
#print axioms guided
end Twist
end
end Harborth.Even47.Fan
