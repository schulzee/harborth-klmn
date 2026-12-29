import Even47FanRay
namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
open Harborth.TripArc.Ordinary Harborth.TripArc.Cut Harborth.Arc.Disks
noncomputable section
variable {l m n t : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}
  {U : D.asOrdinary.Sites} {M : D.asOrdinary.Windows U} {A : ∀ e, Lanes M e}


def copyPos (D : Drawing l m n) (ε : ℝ) (a : Fin t) (v : Fin n) :=
  center D v + ε • ((Layout.base l m ^ a.val,0) : Point)

def move (D : Drawing l m n) (ε : ℝ) : Place (t*n) l m
  | .inl k => copyPos D ε (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  | .inr (.inl i) => D.pos (.inl i)
  | .inr (.inr j) => D.pos (.inr (.inl j))

@[simp] lemma move_copy (D : Drawing l m n) (ε : ℝ) (a : Fin t) (v : Fin n) :
    move D ε (.inl (clone a v)) = copyPos D ε a v := by simp [move,clone]

lemma near (D : Drawing l m n) (i : Upper.V (t*n) l m) :
    Tendsto (fun ε => move D ε i) (𝓝[>] 0) (𝓝 (D.pos (forget i))) := by
  rcases i with k|i|j
  · obtain ⟨⟨a,v⟩,rfl⟩ := finProdFinEquiv.surjective k
    have h : Continuous (fun ε => copyPos D ε a v) := by unfold copyPos; fun_prop
    simpa [copyPos,move,forget,center,cVertex] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  · exact tendsto_const_nhds
  exact tendsto_const_nhds

lemma base_inj {a b : Fin t}
    (e : Layout.base l m ^ a.val = Layout.base l m ^ b.val) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((Layout.shift h).ne e).elim
  · exact h
  exact ((Layout.shift h).ne e.symm).elim

lemma positive : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin

lemma injective (D : Drawing l m n) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Function.Injective (move (t:=t) D ε) := by
  have test (i j : Upper.V (t*n) l m) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), move D ε i = move D ε j → i = j := by
    by_cases eq : forget i = forget j
    · filter_upwards [positive] with ε he k
      rcases i with a|i|i <;> rcases j with b|j|j <;> simp [forget] at eq ⊢
      · apply finProdFinEquiv.symm.injective
        refine Prod.ext ?_ eq
        have e : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 := eq
        have h := congrArg Prod.fst k
        simp only [move,copyPos,e,Prod.fst_add,Prod.smul_fst,smul_eq_mul,
          add_right_inj,mul_right_inj' he.ne'] at h
        exact base_inj h
      all_goals exact eq
    have k := (near D i).prodMk_nhds (near D j)
    have op : IsOpen {x : Point × Point | x.1 ≠ x.2} := isOpen_ne_fun continuous_fst continuous_snd
    filter_upwards [k.eventually (op.eventually_mem (D.inj.ne eq))] with ε h b
    exact (h b).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (test i)] with ε g i j
  exact g i j

def tilt (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (p : Port l m) (v : Fin n) :=
  denom (L v) p (normal A (oldStar p v) (atC p))

def delta (A : ∀ e, Lanes M e) (L : Fin n → Layout l m)
    (ε : ℝ) (i : Wire l m n t) : ℝ :=
  match tag i with
  | none => 0
  | some (p,a,v) => ε * Layout.base l m ^ a.val / tilt A L p v

lemma small (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (i : Wire l m n t) :
    Tendsto (fun ε => delta A L ε i) (𝓝[>] 0) (𝓝 0) := by
  unfold delta
  cases tag i with
  | none => exact tendsto_const_nhds
  | some q =>
    simp only
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (Layout.base l m ^ q.2.1.val)).div_const
        (tilt A L q.1 q.2.2))

lemma distinct (ch : Chords M) (h : Guided D.asOrdinary L) (A : ∀ e, Lanes M e)
    {ε : ℝ} (he : 0 < ε) (i j : Wire l m n t) (ne : i ≠ j) (o : origin i = origin j) :
    delta A L ε i ≠ delta A L ε j := by
  rcases wires i with ⟨ij,rfl⟩|⟨p,a,v,rfl⟩ <;>
    rcases wires j with ⟨kl,rfl⟩|⟨q,b,w,rfl⟩ <;> simp only [origin_fixed,origin_branch] at o
  · exact (ne (congrArg fixed (Sum.inl.inj o))).elim
  · cases q <;> contradiction
  · cases p <;> contradiction
  obtain ⟨rfl,rfl⟩ := old_inj o
  have k : tilt A L p v ≠ 0 := denom_ne ch h A v p
  simp only [delta,tag_branch]
  intro e
  have z := base_inj (mul_left_cancel₀ he.ne' ((div_left_inj' k).mp e))
  exact ne (by rw [z])

#print axioms injective
#print axioms distinct
def tip (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (ε : ℝ) (i : Wire l m n t) (b : Bool) :=
  shift (anchor M (origin i) b) (normal A (origin i) b) (delta A L ε i)

def cap (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (ε : ℝ) (i : Wire l m n t) (b : Bool) :=
  Seg (move D ε (foot i b)) (tip A L ε i b)

def Long (D : Drawing l m n) (L : Fin n → Layout l m) (ε : ℝ)
    (v : Fin n) (a : Fin t) (p : Port l m) (y : Point) : Prop :=
  ∃ r : ℝ, ε * Layout.base l m ^ t < r ∧ y = copyPos D ε a v + r • dir (L v) p

lemma translate {c u : Point} {J : Layout l m} {p : Port l m} (k : denom J p u ≠ 0)
    (r ε x : ℝ) :
    shift (c + r • dir J p) u (ε*x / denom J p u) =
      c + ε • ((x,0) : Point) +
        (r + (dir J p).2 * (ε*x / denom J p u) * u.2) • dir J p := by
  ext <;> by_cases a : J.top p <;> simp [shift,dir,a,denom] at k ⊢ <;> field_simp <;> ring

lemma long (ch : Chords M) (h : Guided D.asOrdinary L) (A : ∀ e, Lanes M e)
    (v : Fin n) (a : Fin t) (p : Port l m) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Long D L ε v a p (tip A L ε (branch p a v) (atC p)) := by
  obtain ⟨r,hr,eq⟩ := ray ch h A v p
  let u := normal A (oldStar p v) (atC p)
  let F := fun ε : ℝ => r + (dir (L v) p).2 * (ε * Layout.base l m ^ a.val / denom (L v) p u) * u.2
  have c : Continuous F := by unfold F; fun_prop
  have d : Continuous (fun ε : ℝ => ε * Layout.base l m ^ t) := by fun_prop
  have k := (isOpen_lt d c).eventually_mem (show (0:ℝ)*Layout.base l m ^ t < F 0 by simpa [F])
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds k] with ε g
  refine ⟨F ε,g,?_⟩
  simp only [tip,origin_branch,delta,tag_branch,eq]
  exact translate (denom_ne ch h A v p) r ε _

#print axioms long
