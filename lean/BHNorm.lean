module
public import BHNormal

@[expose] public section

/-! Autotopism ratios have square norm, with no appeal to group orders. -/
noncomputable section
open scoped Classical
namespace BH
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)

lemma coeff_pre {J : Γ} (hJJ : J*J = 1) (f : F →ₗ[k] F) (a v : F) (i : Γ) :
    coeff i (fun x => f (a*x + v*J x)) =
      coeff i (⇑f)*i a + coeff (J*i) (⇑f)*(J*i) v := by
  have e : (fun x => f (a*x + v*J x)) =
      (∑ g : Γ, (coeff g (⇑f)*g a) • (⇑g)) +
      (∑ g : Γ, (coeff g (⇑f)*g v) • (⇑(J*g))) := by
    funext x
    rw [expand_map]
    simp only [map_add, map_mul, mul_add, Finset.sum_add_distrib, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, AlgEquiv.mul_apply, gal_swap J, mul_assoc]
  rw [e, map_add, map_sum, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, coeff_gal, ite_eq_left rfl, smul_eq_mul, mul_one, Finset.sum_eq_single (J*i)]
    · rw [map_smul, ← mul_assoc J J, hJJ, one_mul, coeff_gal, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro g _ hg
      have hgi : J*g ≠ i := by
        intro h
        apply hg
        rw [← h, ← mul_assoc, hJJ, one_mul]
      rw [map_smul, coeff_gal, ite_eq_right hgi, smul_zero]
    · simp
  · intro g _ hg
    rw [map_smul, coeff_gal, ite_eq_right hg, smul_zero]
  · simp

lemma ratio_minor {J : Γ} (hJJ : J*J = 1) {M N : E} {a v : F} (ha : J a = a)
    (hr : ∀ x, N x = M (a*x + v*J x)) (i : Γ) :
    minor J N i (J*i) = i (a^2-v*J v) * minor J M i (J*i) := by
  have hb (g : Γ) : mcoef N g = mcoef M g*g a + mcoef M (J*g)*(J*g) v := by
    unfold mcoef
    rw [show ⇑N = (fun x => M (a*x+v*J x)) from funext hr]
    exact coeff_pre hJJ M.toLinearMap a v g
  have hf (g : Γ) : ccoef J N g = ccoef J M g*g a + ccoef J M (J*g)*(J*g) v := by
    unfold ccoef
    simp only [hr]
    exact coeff_pre hJJ (J.toAlgHom.toLinearMap.comp M.toLinearMap) a v g
  have e : J*(J*i) = i := by rw [← mul_assoc, hJJ, one_mul]
  simp only [minor, hb, hf, e, map_sub, map_mul, map_pow, AlgEquiv.mul_apply, gal_swap J i, ha]
  ring

/-- Only the displayed form of the ratio is assumed. Self-adjointness will imply
that every ratio arising from a commutative isotope has this form. -/
theorem autotopy_square_norm {J S : Γ} {β ω : F} {M N L : E}
    (h2 : (2:F) ≠ 0) (hβ : β ≠ 0) (hw : J ω = -ω) (hw0 : ω ≠ 0)
    (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1) (hSS : S*S ≠ J)
    (hS₂ : S*S ≠ 1) (hS₃ : S*S*S ≠ J)
    (h : ∀ x y, L (galProduct J S β ω x y) = galProduct J S β ω (M x) (N y))
    {a v : F} (ha : J a = a) (hr : ∀ x, N x = M (a*x + v*J x)) :
    ∃ u : F, u ≠ 0 ∧ J u = u ∧ S u = u ∧ a^2 - v*J v = u^2 := by
  have r := entry_rules hJJ h2 hw hw0 h
  have hz := autotopy_block r hβ hJJ hJ hS hSS hS₂ hS₃
  obtain ⟨i,hi,hij,det⟩ := regular_block r h2 hJJ hJ hS hz
  obtain ⟨u,hu,hju,hb,hf⟩ := column_ratio r hJJ hJ hS hi hij det
  have hsj : S ≠ J := fun e => hS₂ (by rwa [e])
  have hsu := ratio_fixed r hJJ hJ hS hSS hsj hβ hz (trace_symmetric hJJ h2 hw hw0 h)
    hi det hu hju hb hf
  have he : i (a^2 - v*J v) = u^2 := by
    apply mul_right_cancel₀ det
    rw [← ratio_minor hJJ ha hr]
    simp only [minor, mcoef_shift hJJ, ccoef_shift, hb, hf, map_neg, map_mul, hju]
    ring
  refine ⟨i⁻¹ u, (map_ne_zero_iff _ (i⁻¹).injective).mpr hu, ?_, ?_, ?_⟩
  · rw [gal_swap J, hju]
  · rw [gal_swap S, hsu]
  · rw [← map_pow, ← he, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
#print axioms autotopy_square_norm
end BH
