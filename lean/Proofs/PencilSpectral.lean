import PencilSpectralPaths
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a b c : ℕ}
  (D : Drawing a b c) (P : Paths D K)

abbrev Region := {p : Path a b c // Clear D K P.cut p}

def next (u v : Region D P) := ∃ e, u.val = e :: v.val
def root : Region D P := ⟨[],.nil⟩

omit [CharP K 2] [Infinite K] in
lemma reaches (u : Region D P) :
    Relation.ReflTransGen (next D P) u (root D P) := by
  rcases u with ⟨p,h⟩
  induction h with
  | nil => exact .refl
  | @cons e p h hp ih => exact .head ⟨e,rfl⟩ ih

theorem from_paths (L : Labels K a b c) (P : Paths D K) : FacesFull L D a b c := by
  refine ⟨Region D P,?_⟩
  intro z hz hx
  obtain ⟨M,hM⟩ := global D L z P hz hx
  let i := edgeIdx (2*a+1) (2*b+1) (2*c+1)
  have val (k) : weighted (Xmat L a b c) (weight L) z k = α L z (i k) :=
    diag_eval L _ _ _ z k
  refine ⟨{
    root := root D P
    face := fun u => M + integrate L z u.val
    label := fun k => X L (i k)
    nonzero := fun k => X_ne L (i k)
    side := fun k => ⟨P.side (i k),P.ok _⟩
    eigen := fun k => by rw [val]; exact hM _ _ (P.fit _)
    adj := next D P
    connected := reaches D P
    step := ?_ }⟩
  rintro ⟨p,h⟩ ⟨q,hq⟩ ⟨e,he⟩
  change p = e :: q at he
  subst p
  cases h with
  | cons f _ =>
    refine ⟨i.symm e,?_⟩
    rw [val,Equiv.apply_symm_apply]
    have eq : integrate L z (e::q) = J L z e + integrate L z q := by simp [integrate]
    refine ⟨?_, hM e q f,?_⟩
    · change (M + integrate L z (e::q)) (X L e) = _
      rw [eq,LinearMap.add_apply,LinearMap.add_apply,J_self,zero_add]
      exact hM e q f
    · intro y
      refine ⟨-(μ L e * (pairing z (X L e) y + pairing z y (X L e))),?_⟩
      change (M + integrate L z q) y = (M + integrate L z (e::q)) y + _
      rw [eq,neg_smul]
      simp only [LinearMap.add_apply,J,LinearMap.coe_mk,AddHom.coe_mk]
      abel

def DualPaths : Prop :=
  ∀ (a b c : ℕ), 0 < c → ∀ D : Drawing a b c,
    Nonempty (Paths D (Field3 (2*a+1) (2*b+1) (2*c+1)))

theorem spectral_of_dual_paths (h : DualPaths) : SpectralFull := by
  intro a b c hc D
  let _ := charTwo (2*a+1) (2*b+1) (2*c+1)
  let _ := infinite (l:=2*a+1) (m:=2*b+1) (n:=2*c+1) (by omega)
  exact from_paths D _ (h a b c hc D).some

#print axioms spectral_of_dual_paths
end
end Harborth.BasePaper.Pencil.Spectrum
