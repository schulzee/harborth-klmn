import Even47FanWindows
namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
open Harborth.TripArc.Ordinary Harborth.TripArc.Cut Harborth.Arc.Disks
noncomputable section
variable {l m n t : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}
  {U : D.asOrdinary.Sites} {M : D.asOrdinary.Windows U} {A : ∀ e, Lanes M e}

variable {e f : Edge l m n} {b d : Bool} {x y z u : Point} {i j : Wire l m n t}
def copied (i : Wire l m n t) (b : Bool) := ∃ v : Fin n, foot (origin i) b = cVertex v

lemma copied_iff (i : Wire l m n t) (b : Bool) :
    copied i b ↔ ∃ p a v, i = branch (l:=l) (m:=m) (n:=n) (t:=t) p a v ∧ b = atC p := by
  constructor
  · rintro ⟨v,eq⟩
    rcases wires i with ⟨ij,rfl⟩|⟨p,a,w,rfl⟩
    · cases b <;> simp [foot,cVertex,Upper.ends] at eq
    refine ⟨p,a,w,rfl,?_⟩
    cases p <;> cases b <;> simp [foot,cVertex,Upper.ends,oldStar] at eq <;> rfl
  rintro ⟨p,a,v,rfl,rfl⟩
  exact ⟨v,by rw [origin_branch,foot_old]⟩

lemma plain_pos (D : Drawing l m n) (ε : ℝ) (k : ¬copied i b) :
    move D ε (foot i b) = D.pos (foot (origin i) b) := by
  rw [foot_origin]
  unfold copied at k
  rw [foot_origin] at k
  generalize foot i b = w at k ⊢
  rcases w with a|g|s
  · exact (k ⟨_,rfl⟩).elim
  · rfl
  rfl

lemma anchor_ne (A : ∀ e, Lanes M e) (e : Edge l m n) (b : Bool) :
    anchor M e b ≠ D.pos (foot e b) := by
  have ht := transverse A e b
  intro h
  simp [h,Band.side,det] at ht

lemma plain_two (ch : Chords M) (A : ∀ e, Lanes M e) (L : Fin n → Layout l m)
    (eq : foot (origin i) b = foot (origin j) d) (ne : origin i ≠ origin j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ Seg (D.pos (foot (origin j) d)) (tip A L ε i b),
      z ∈ Seg (D.pos (foot (origin j) d)) (tip A L ε j d) → z = D.pos (foot (origin j) d) := by
  have a := anchor_ne A (origin i) b
  rw [eq] at a
  obtain ⟨u,k,h⟩ := bend a (anchor_ne A (origin j) d).symm (by
    intro z hz m
    rw [Seg,segment_symm] at hz
    rw [← eq] at hz ⊢
    exact window_only ch ne hz (window_subset ch _ _ m))
  have ct : Continuous (Band.side (D.pos (foot (origin j) d)) u) := by unfold Band.side det; fun_prop
  filter_upwards [(near_tip A L i b).eventually ((isOpen_lt continuous_const ct).eventually_mem
      (left_finish k)), (near_tip A L j d).eventually ((isOpen_lt ct continuous_const).eventually_mem h)]
    with ε l r z g f
  have test {b : Bool} {c y : Point} (k : orient b c u y < 0) (t : z ∈ Seg c y) :
      z = c ∨ orient b c u z < 0 := by
    rw [Seg,segment_symm] at t
    simpa using orient_seg k (s:=0) (z:=z) (by simpa [Seg] using t)
  rcases test (b:=false) (neg_lt_zero.mpr l) g with hz|hz
  · exact hz
  rcases test (b:=true) r f with q|q
  · exact q
  exact (lt_asymm (neg_lt_zero.mp hz) q).elim

lemma plain_one {s r : ℝ} (k : Band.side x u y ≠ 0) (ne : s ≠ r)
    (a : z ∈ Seg x (shift y u s)) (g : z ∈ Seg x (shift y u r)) : z = x := by
  obtain ⟨t,_,_,rfl⟩ := segment_line.mp a
  obtain ⟨v,_,_,e⟩ := segment_line.mp g
  have m := det_self x (shift y u s) t
  rw [← e,det_line] at m
  have f : det x (shift y u s) (shift y u r) = (s-r)*Band.side x u y := by
    simp [det,shift,Band.side]; ring
  rw [f,show det x (shift y u s) x = 0 by simp [det],mul_zero,zero_add] at m
  have ve := (mul_eq_zero.mp m).resolve_right (mul_ne_zero (sub_ne_zero.mpr ne) k)
  rw [← e,ve]
  simp [Upper.line]

lemma foot_ne (e : Edge l m n) : foot e false ≠ foot e true := by
  rcases e with e|e|e <;> simp [foot,Upper.ends]

lemma plain (ch : Chords M) (h : Guided D.asOrdinary L) (A : ∀ e, Lanes M e)
    (i j : Wire l m n t) (b d : Bool) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), i ≠ j → ¬copied i b → ∀ z ∈ cap A L ε i b,
      z ∈ cap A L ε j d → z ∈ Set.range (move (t:=t) D ε) := by
  by_cases eq : foot (origin i) b = foot (origin j) d
  · by_cases e : origin i = origin j
    · have bd : b = d := by
        rw [e] at eq
        cases b <;> cases d
        · rfl
        · exact (foot_ne _ eq).elim
        · exact (foot_ne _ eq.symm).elim
        rfl
      subst d
      filter_upwards [positive] with ε he ne k z a g
      have u : ¬ copied j b := by unfold copied; rw [← eq]; exact k
      unfold cap tip at a g
      rw [plain_pos D ε k,e] at a
      rw [plain_pos D ε u] at g
      exact ⟨foot j b, (plain_pos D ε u).trans
        (plain_one (transverse A (origin j) b) (distinct ch h A he i j ne e) a g).symm⟩
    filter_upwards [plain_two ch A L eq e] with ε r ne k z a g
    have u : ¬ copied j d := by unfold copied; rw [← eq]; exact k
    unfold cap at a g
    rw [plain_pos D ε k,eq] at a
    rw [plain_pos D ε u] at g
    exact ⟨foot j d,(plain_pos D ε u).trans (r _ a g).symm⟩
  filter_upwards [(near_cap A L i b).disj (near_cap A L j d) (windows_apart ch eq)] with ε r _ _ z a g
  exact (Set.disjoint_left.mp r a g).elim

#print axioms plain

@[simp] lemma foot_branch (p : Port l m) (a : Fin t) (v : Fin n) :
    foot (branch p a v) (atC p) = .inl (clone a v) := by cases p <;> rfl

def arm (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (ε : ℝ)
    (p : Port l m) (a : Fin t) (v : Fin n) := tip A L ε (branch p a v) (atC p)

@[simp] lemma cap_branch (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (ε : ℝ)
    (p : Port l m) (a : Fin t) (v : Fin n) :
    cap A L ε (branch p a v) (atC p) = Seg (copyPos D ε a v) (arm A L ε p a v) := by
  rw [cap,foot_branch,move_copy]; rfl

lemma cap_vertex (ch : Chords M) (h : Guided D.asOrdinary L) (A : ∀ e, Lanes M e)
    (i : Wire l m n t) (b : Bool) (v : Upper.V (t*n) l m) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), move D ε v ∈ cap A L ε i b → v = foot i b := by
  by_cases k : forget v = foot (origin i) b
  · by_cases c : copied i b
    · obtain ⟨p,a,w,rfl,rfl⟩ := (copied_iff _ _).mp c
      rw [origin_branch,foot_old] at k
      rcases v with u|g|g
      · obtain ⟨⟨r,v⟩,rfl⟩ := finProdFinEquiv.surjective u
        simp [forget,cVertex] at k
        subst v
        filter_upwards [positive,long ch h A w a p] with ε he len hit
        rw [cap_branch] at hit
        change move D ε (.inl (clone r w)) ∈ _ at hit
        rw [move_copy] at hit
        rw [foot_branch,len.avoids he hit]
        rfl
      all_goals simp [forget,cVertex] at k
    rw [foot_origin] at k
    unfold copied at c
    rw [foot_origin] at c
    apply Eventually.of_forall
    intro ε _
    generalize foot i b = w at k c ⊢
    rcases w with u|g|g
    · exact (c ⟨_,rfl⟩).elim
    all_goals rcases v with v|v|v <;> simp [forget] at k ⊢ <;> exact k
  have r : NearSet (fun ε => {move D ε v}) {D.pos (forget v)} :=
    ⟨isClosed_singleton,fun O op sub => ((near D v).eventually
      (op.eventually_mem (sub (Set.mem_singleton _)))).mono fun _ m => Set.singleton_subset_iff.mpr m⟩
  filter_upwards [r.disj (near_cap A L i b)
    (Set.disjoint_singleton_left.mpr fun a => k (window_vertex ch a))] with ε dis a
  exact (Set.disjoint_singleton_left.mp dis a).elim

#print axioms cap_vertex

structure Safe (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (ε : ℝ) (t : ℕ) : Prop where
  pos : 0 < ε
  inj : Function.Injective (move (t:=t) D ε)
  reach : ∀ p (a : Fin t) v, Long D L ε v a p (arm A L ε p a v)
  free : ∀ (i : Wire l m n t) b v, move D ε v ∈ cap A L ε i b → v = foot i b
  separate : ∀ (i j : Wire l m n t) b d, foot (origin i) b ≠ foot (origin j) d →
    Disjoint (cap A L ε i b) (cap A L ε j d)
  basic : ∀ (i j : Wire l m n t) b d, i ≠ j → ¬copied i b → ∀ z ∈ cap A L ε i b,
    z ∈ cap A L ε j d → z ∈ Set.range (move (t:=t) D ε)
  join : ∀ (i j : Wire l m n t) b, ∀ z ∈ core A (delta A L ε) i,
    z ∈ cap A L ε j b → i = j ∧ z = tip A L ε j b
  proper : ∀ (i : Wire l m n t) b, move D ε (foot i b) ≠ tip A L ε i b

lemma safe (ch : Chords M) (h : Guided D.asOrdinary L) (A : ∀ e, Lanes M e) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Safe A L ε t := by
  have sep (i j : Wire l m n t) (b d : Bool) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), foot (origin i) b ≠ foot (origin j) d →
        Disjoint (cap A L ε i b) (cap A L ε j d) := by
    by_cases e : foot (origin i) b = foot (origin j) d
    · exact Eventually.of_forall fun _ k => (k e).elim
    exact ((near_cap A L i b).disj (near_cap A L j d) (windows_apart ch e)).mono fun _ z _ => z
  have proper (i : Wire l m n t) (b : Bool) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), move D ε (foot i b) ≠ tip A L ε i b := by
    filter_upwards [base_side A i b] with ε h k
    rw [k,tip,orient_shift] at h
    exact (lt_irrefl _ h)
  filter_upwards [positive,injective (t:=t) D,
    eventually_all.mpr (fun p => eventually_all.mpr fun a : Fin t => eventually_all.mpr
      fun v => long ch h A v a p),
    eventually_all.mpr (fun i : Wire l m n t => eventually_all.mpr fun b => eventually_all.mpr
      (cap_vertex ch h A i b)),
    eventually_all.mpr (fun i => eventually_all.mpr fun j => eventually_all.mpr fun b =>
      eventually_all.mpr (sep i j b)),
    eventually_all.mpr (fun i : Wire l m n t => eventually_all.mpr fun j => eventually_all.mpr fun b =>
      eventually_all.mpr (plain ch h A i j b)),
    eventually_all.mpr (fun i : Wire l m n t => eventually_all.mpr fun j => eventually_all.mpr
      (core_cap ch h A i j)),
    eventually_all.mpr (fun i => eventually_all.mpr (proper i))] with ε e a b c d f g k
  exact ⟨e,a,b,c,d,f,g,k⟩

#print axioms safe


