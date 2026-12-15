module
public import BHSupport

@[expose] public section

/-! Entries of the two pulled-back target coordinates. -/

noncomputable section
namespace BH
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)

def mcoef (M : E) (i : Γ) : F := coeff i (⇑M)
def ccoef (J : Γ) (M : E) (i : Γ) : F := coeff i (fun x => J (M x))
def hentry (J : Γ) (M N : E) (i j : Γ) : F :=
  ccoef J M i * mcoef N j + mcoef M i * ccoef J N j
def ventry (J T : Γ) (β : F) (M N : E) (i j : Γ) : F :=
  β * (mcoef M i * T (mcoef N (T⁻¹*j)) + T (mcoef M (T⁻¹*i)) * mcoef N j) +
  J β * (ccoef J M i * T (ccoef J N (T⁻¹*j)) + T (ccoef J M (T⁻¹*i)) * ccoef J N j)

lemma read_real (J : Γ) (M N : E) (i j : Γ) :
    entry i j (fun x y => realPart J (M x) (N y)) = hentry J M N i j := by
  simp only [realPart, entry_add, entry_outer]
  rfl

lemma read_trace (J T : Γ) (β : F) (M N : E) (i j : Γ) :
    entry i j (fun x y => tracePart J T β (M x) (N y)) = ventry J T β M N i j := by
  have hM (U : E) (u : Γ) : coeff u (fun x => T (U x)) = T (mcoef U (T⁻¹*u)) :=
    coeff_post_neg U.toLinearMap T u
  have hC (U : E) (u : Γ) : coeff u (fun x => T (J (U x))) = T (ccoef J U (T⁻¹*u)) :=
    coeff_post_neg (J.toAlgHom.toLinearMap.comp U.toLinearMap) T u
  simp only [tracePart, map_add, map_mul, gal_swap J T, entry_add, entry_scale, entry_outer]
  rw [hM, hM, hC, hC]
  rfl

lemma ccoef_shift (J : Γ) (M : E) (i : Γ) : ccoef J M (J*i) = J (mcoef M i) :=
  coeff_post M.toLinearMap J i

lemma mcoef_shift {J : Γ} (hJJ : J*J = 1) (M : E) (i : Γ) :
    mcoef M (J*i) = J (ccoef J M i) := by
  have h : ccoef J M (J*(J*i)) = J (mcoef M (J*i)) := ccoef_shift J M (J*i)
  rw [← mul_assoc, hJJ, one_mul] at h
  rw [h, ← AlgEquiv.mul_apply, hJJ]
  rfl

lemma hentry_shift {J : Γ} (hJJ : J*J = 1) (M N : E) (i j : Γ) :
    hentry J M N (J*i) (J*j) = J (hentry J M N i j) := by
  simp only [hentry, mcoef_shift hJJ, ccoef_shift, map_add, map_mul]
  ring

lemma hentry_exists (J : Γ) (h2 : (2:F) ≠ 0) (M N : E) :
    ∃ i j : Γ, hentry J M N i j ≠ 0 := by
  let r := fun x y => realPart J (M x) (N y)
  have hx (x : F) : ∃ f : F →ₗ[k] F, r x = ⇑f := by
    exact ⟨J (M x) • N.toLinearMap + M x • (J.toAlgHom.toLinearMap.comp N.toLinearMap), rfl⟩
  have hy (y : F) : ∃ f : F →ₗ[k] F, (fun x => r x y) = ⇑f := by
    refine ⟨N y • (J.toAlgHom.toLinearMap.comp M.toLinearMap) + J (N y) • M.toLinearMap, ?_⟩
    funext x
    change J (M x) * N y + M x * J (N y) = N y * J (M x) + J (N y) * M x
    ring
  by_contra! h
  have hh := entry_eq_zero_iff r hx hy
    (fun i j => (read_real J M N i j).trans (h i j)) (M.symm 1) (N.symm 1)
  apply h2
  simpa [r, realPart, one_add_one_eq_two] using hh

/-- The support and symmetry information used in lag recovery. -/
structure EntryRules (J S T : Γ) (β : F) (M N : E) : Prop where
  symmetric : ∀ i j, hentry J M N i j = hentry J M N j i
  forbidden : ∀ {i j}, ¬ allowed J S i j → hentry J M N i j = 0 ∧ ventry J T β M N i j = 0

lemma entry_rules {J S T : Γ} (hJJ : J*J = 1)
    {β ω β' ω' : F} (h2 : (2:F) ≠ 0) (hw : J ω' = -ω') (hw0 : ω' ≠ 0)
    {M N L : E}
    (h : ∀ x y, L (galProduct J S β ω x y) = galProduct J T β' ω' (M x) (N y)) :
    EntryRules J S T β' M N := by
  obtain ⟨f, g, hf, hg⟩ := isotopy_projections hJJ h2 hw hw0 h
  constructor
  · intro i j
    have hsym (x y : F) : realPart J (M x) (N y) = realPart J (N x) (M y) := by
      rw [hf, product_swap, ← hf]
      unfold realPart
      ring
    rw [← read_real, show (fun x y => realPart J (M x) (N y)) =
      (fun x y => realPart J (N x) (M y)) from funext (fun x => funext (hsym x)), read_real]
    unfold hentry
    ring
  · intro i j hbad
    rw [← read_real, ← read_trace]
    simp only [hf, hg, forbidden_projection hJJ hbad]
    exact ⟨trivial, trivial⟩
end BH
