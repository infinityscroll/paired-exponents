module
public import BHData

@[expose] public section

/-! Construction of quadratic coordinates for the adjoint algebra. -/
noncomputable section
namespace BH
variable {F : Type*} [Field F]

lemma pre_zero (P : F → F → F) (hp : CommPresemifield P) (x : F) : P x 0 = 0 := by
  have h := hp.2.1 x 0 0
  rw [add_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

lemma selfadj_regular {P : F → F → F} (hp : CommPresemifield P) {R : F → F}
    (hr : SelfAdj P R) (hne : ∃ x, R x ≠ 0) {y : F} (hy : R y = 0) : y = 0 := by
  obtain ⟨x,hx⟩ := hne
  by_contra hy0
  apply hp.2.2.2 _ _ hx hy0
  rw [hr, hy, pre_zero P hp]

variable {k : Type*} [Field k] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)

/-- The coefficient v determines the non-scalar self-adjoint. Its square is
the scalar ζ², where ζ lies in the quadratic extension of the fixed field. -/
structure AdjModel (g J S : Γ) (β ω : F) (q : ℕ) (v ζ : F) : Prop where
  data : BHData g J S β ω q
  vn : v ≠ 0
  zn : ζ ≠ 0
  skew : β*v = J β * J (S v)
  norm : v*J v = ζ^2
  neg : g ζ = -ζ

lemma skew_norm_fixed {g J S : Γ} {β ω v : F} {q : ℕ} (D : BHData g J S β ω q)
    (hv : β*v = J β * J (S v)) : g (v*J v) = v*J v := by
  have hc := congrArg J hv
  simp only [map_mul, jj_apply D.jj] at hc
  have hs : S (v*J v) = v*J v := by
    rw [map_mul, gal_swap S J]
    apply mul_left_cancel₀ (mul_ne_zero D.beta ((map_ne_zero_iff J J.injective).mpr D.beta))
    calc
      _ = (J β * J (S v)) * (β * S v) := by ring
      _ = _ := by rw [← hv, ← hc]; ring
  apply D.fix
  rw [hs, map_mul, jj_apply D.jj, mul_comm]

lemma no_fixed_root {g J S : Γ} {β ω v ζ : F} {q : ℕ} (D : BHData g J S β ω q)
    (hv : β*v = J β * J (S v)) (hv0 : v ≠ 0) (hn : v*J v = ζ^2) :
    g ζ ≠ ζ := by
  intro h
  obtain ⟨hj,hs⟩ := D.small ζ h
  let R := fun x => ζ*x + v*J x
  have hr : SelfAdj (galProduct J S β ω) R := form_adjoint D.jj (gal_swap J S) hj hs hv
  have hne : ∃ x, R x ≠ 0 := by
    by_contra! e
    have hzero (x : F) : ζ*x + v*J x = 0*x + 0*J x := by rw [zero_mul, zero_mul, add_zero]; exact e x
    exact hv0 (separate D.two D.jw D.omega hzero).2
  have hzero (x : F) : ζ*x + (-v)*J x = 0*x + 0*J x := by
    rw [zero_mul, zero_mul, add_zero]
    apply selfadj_regular D.pre hr hne
    unfold R
    simp only [map_add, map_mul, map_neg, jj_apply D.jj, hj]
    linear_combination -x * hn
  exact (neg_ne_zero.mpr hv0) (separate D.two D.jw D.omega hzero).2

lemma adj_model_exists {g J S : Γ} {β ω : F} {q : ℕ} (D : BHData g J S β ω q) :
    ∃ v ζ : F, AdjModel g J S β ω q v ζ := by
  obtain ⟨v,hvn,hv⟩ := D.skew
  have hj : J (v*J v) = v*J v := by rw [map_mul, jj_apply D.jj, mul_comm]
  obtain ⟨ζ,hζ⟩ := (D.sq _ hj).exists_sq
  have hzn : ζ ≠ 0 := by
    intro hz
    exact mul_ne_zero hvn ((map_ne_zero_iff J J.injective).mpr hvn) (by rw [hζ, hz]; simp)
  have hgs := skew_norm_fixed D hv
  rw [hζ, map_pow] at hgs
  have hgz := (sq_eq_sq_iff_eq_or_eq_neg.mp hgs).resolve_left (no_fixed_root D hv hvn hζ)
  exact ⟨v,ζ,D,hvn,hzn,hv,hζ,hgz⟩

omit [Finite F] in
lemma skew_ratio_fixed {g J S : Γ} {β ω v ζ w : F} {q : ℕ} (A : AdjModel g J S β ω q v ζ)
    (hw : β*w = J β * J (S w)) : g (w/v) = w/v := by
  apply A.data.fix
  rw [map_div₀, map_div₀]
  have hn := (map_ne_zero_iff J J.injective).mpr A.data.beta
  rw [← mul_div_mul_left _ _ hn, ← hw, ← A.skew, mul_div_mul_left _ _ A.data.beta]
end BH
