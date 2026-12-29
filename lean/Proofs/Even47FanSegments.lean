import Even47FanOffsets
namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
open Harborth.TripArc.Ordinary Harborth.TripArc.Cut Harborth.Arc.Disks
noncomputable section
variable {l m n t : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}
  {U : D.asOrdinary.Sites} {M : D.asOrdinary.Windows U} {A : ∀ e, Lanes M e}

variable {v : Fin n} {a b c : Fin t} {p q r : Port l m} {ε : ℝ} {x y z : Point}

def embed (D : Drawing l m n) (t : ℕ) (v : Fin n) (ε : ℝ) (z : Point) :=
  center D v + ε • ((z.1,Layout.base l m ^ t * z.2) : Point)

lemma scale_pos (l m t : ℕ) (he : 0 < ε) : 0 < ε * Layout.base l m ^ t :=
  mul_pos he (pow_pos (lt_trans zero_lt_one (Layout.base_gt _ _)) _)

lemma emb_inj (D : Drawing l m n) (t : ℕ) (v : Fin n) (he : 0 < ε) :
    Function.Injective (embed D t v ε) := by
  intro x y h
  have g := smul_right_injective Point he.ne' (add_left_cancel h)
  have f := congrArg Prod.fst g
  have k := congrArg Prod.snd g
  exact Prod.ext f (mul_left_cancel₀
    (pow_pos (lt_trans zero_lt_one (Layout.base_gt l m)) t).ne' k)

lemma position (D : Drawing l m n) (L : Fin n → Layout l m)
    (v : Fin n) (a : Fin t) (p : Port l m) (ε s : ℝ) :
    embed D t v ε ((L v).pos a s p) =
      copyPos D ε a v + (s * (ε * Layout.base l m ^ t)) • dir (L v) p := by
  ext <;> by_cases h : (L v).top p <;> simp [embed,copyPos,Layout.pos,dir,h] <;> ring

lemma Long.coord (h : Long D L ε v a p x) (he : 0 < ε)
    (m : z ∈ Seg (copyPos D ε a v) x) :
    ∃ s : ℝ, 0 ≤ s ∧ embed D t v ε ((L v).pos a s p) = z := by
  obtain ⟨r,hr,rfl⟩ := h
  rw [Seg,segment_eq_image'] at m
  obtain ⟨u,hu,rfl⟩ := m
  have hh := scale_pos l m t he
  exact ⟨u*r/(ε*Layout.base l m^t),div_nonneg (mul_nonneg hu.1 (hh.trans hr).le) hh.le,
    by rw [position,div_mul_cancel₀ _ hh.ne',add_sub_cancel_left,mul_smul]⟩

lemma Long.inner (h : Long D L ε v a p x) (he : 0 < ε)
    {s : ℝ} (hs : 0 < s) (ls : s < 1) :
    Inner (copyPos D ε a v) x (embed D t v ε ((L v).pos a s p)) := by
  obtain ⟨r,hr,rfl⟩ := h
  rw [position]
  have hh := scale_pos l m t he
  have hp := hh.trans hr
  have hl := (mul_lt_of_lt_one_left hh ls).trans hr
  refine ⟨?_,?_,?_⟩
  · rw [Seg,segment_eq_image']
    exact ⟨_,⟨div_nonneg (mul_pos hs hh).le hp.le,(div_lt_one hp |>.mpr hl).le⟩,
      by simp only [add_sub_cancel_left,← mul_smul,div_mul_cancel₀ _ hp.ne']⟩
  · simpa using (smul_ne_zero (mul_pos hs hh).ne' (dir_ne (L v) p))
  exact fun k => hl.ne (smul_left_injective ℝ (dir_ne _ _) (add_left_cancel k))

lemma zero_coord (J : Layout l m) {s : ℝ}
    (e : J.pos a 0 p = J.pos b s q) : a = b ∧ s = 0 := by
  have u := congrArg Prod.snd e
  have hs : s = 0 := by by_cases h : J.top q <;> simpa [Layout.pos,h] using u.symm
  refine ⟨base_inj (l:=l) (m:=m) ?_,hs⟩
  simpa [Layout.pos,hs] using congrArg Prod.fst e

lemma Long.avoids (h : Long D L ε v a p x) (he : 0 < ε)
    (m : copyPos D ε b v ∈ Seg (copyPos D ε a v) x) : a = b := by
  obtain ⟨s,_,e⟩ := h.coord he m
  have ee : embed D t v ε ((L v).pos b 0 p) = copyPos D ε b v := by simp [position]
  exact (zero_coord (L v) (emb_inj D t v he (ee.trans e.symm))).1.symm

#print axioms Long.inner
#print axioms Long.avoids


lemma Long.hit (h : Long D L ε v a p x) (g : Long D L ε v b q y) (he : 0 < ε)
    (ne : p = q → a ≠ b) (m : z ∈ Seg (copyPos D ε a v) x)
    (k : z ∈ Seg (copyPos D ε b v) y) (nz : z ≠ copyPos D ε a v) :
    a ≠ b ∧ (L v).Hit a b p q ∧ ∃ s : ℝ, 0 < s ∧
      (L v).pos a s p = (L v).pos b s q ∧ embed D t v ε ((L v).pos a s p) = z := by
  obtain ⟨s,hs,e⟩ := h.coord he m
  obtain ⟨u,hu,f⟩ := g.coord he k
  have eq := emb_inj D t v he (e.trans f.symm)
  have ps := hs.lt_of_ne (by rintro rfl; exact nz (by simpa [position] using e.symm))
  have pu := hu.lt_of_ne (by rintro rfl; exact ps.ne' (zero_coord _ eq.symm).2)
  have ab : a ≠ b := by
    rintro rfl
    exact ne ((L v).same_copy ps pu eq).1 rfl
  obtain ⟨a1,rfl⟩ := (L v).hit_of_eq ab ps pu eq
  exact ⟨ab,a1,s,ps,eq,e⟩

lemma Long.cross (h : Long D L ε v a p x) (g : Long D L ε v b q y) (he : 0 < ε)
    (hit : (L v).Hit a b p q) :
    ∃ z, Inner (copyPos D ε a v) x z ∧ Inner (copyPos D ε b v) y z ∧
      TransverseAt (Seg (copyPos D ε a v) x) (Seg (copyPos D ε b v) y) z ∧
      ∀ w ∈ Seg (copyPos D ε a v) x, w ∈ Seg (copyPos D ε b v) y → w = z := by
  have ab : a ≠ b := by rintro rfl; simp [Layout.Hit] at hit
  obtain ⟨s,u,hs,ls,hu,lu,e⟩ := ((L v).hit_iff ab).mp hit
  obtain ⟨_,rfl⟩ := (L v).same_height hs hu e
  have i := h.inner he hs ls
  have j := g.inner he hs ls
  rw [← e] at j
  have only : ∀ w ∈ Seg (copyPos D ε a v) x, w ∈ Seg (copyPos D ε b v) y →
      w = embed D t v ε ((L v).pos a s p) := by
    intro w m k
    have nz : w ≠ copyPos D ε a v := by rintro rfl; exact ab.symm (g.avoids he k)
    obtain ⟨_,_,u,_,f,d⟩ := h.hit g he (fun _ => ab) m k nz
    rw [(L v).unique_crossing ab hs e f]
    exact d.symm
  exact ⟨_,i,j,⟨_,_,_,_,inner_cross i j only,Eventually.of_forall fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩,only⟩

lemma Long.triple (h : Long D L ε v a p x) (g : Long D L ε v b q y)
    {w : Point} (f : Long D L ε v c r w) (he : 0 < ε)
    (ab : p = q → a ≠ b) (bc : q = r → b ≠ c) (ac : p = r → a ≠ c)
    (i : z ∈ Seg (copyPos D ε a v) x) (j : z ∈ Seg (copyPos D ε b v) y)
    (k : z ∈ Seg (copyPos D ε c v) w)
    (nz : z ≠ copyPos D ε a v) (ny : z ≠ copyPos D ε b v) : False := by
  obtain ⟨ab',_,s,hs,e,u⟩ := h.hit g he ab i j nz
  obtain ⟨ac',_,s',hs',d,u'⟩ := h.hit f he ac i k nz
  have bc' := (g.hit f he bc j k ny).1
  have same := emb_inj D t v he (u.trans u'.symm)
  obtain ⟨_,rfl⟩ := (L v).same_height hs hs' same
  have ed := e.symm.trans d
  rcases lt_or_gt_of_ne ab' with a1|a1 <;> rcases lt_or_gt_of_ne bc' with a2|a2 <;>
    rcases lt_or_gt_of_ne ac' with a3|a3 <;>
    first | exact (L v).no_triple a1 a2 hs e ed
          | exact (L v).no_triple a3 a2 hs d ed.symm
          | exact (L v).no_triple a1 a3 hs e.symm d
          | exact (L v).no_triple a2 a3 hs ed d.symm
          | exact (L v).no_triple a3 a1 hs d.symm e
          | exact (L v).no_triple a2 a1 hs ed.symm e.symm

#print axioms Long.cross
#print axioms Long.triple
