module
public import BHNorm

@[expose] public section

/-!
# Self-adjoint endomorphisms

The self-adjoint identity alone forces additivity. The real coordinate first
gives a two-term expansion. Extracting one Frobenius coefficient from the trace
coordinate determines both scalar conditions.
-/
noncomputable section
namespace BH
def SelfAdj {F : Type*} (P : F → F → F) (R : F → F) : Prop :=
  ∀ x y, P (R x) y = P x (R y)

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)

omit [Finite F] in
lemma jj_apply {J : Γ} (hJJ : J*J = 1) (z : F) : J (J z) = z := by
  rw [← AlgEquiv.mul_apply, hJJ]
  rfl

omit [Finite F] in
lemma separate {J : Γ} {ω : F} (h2 : (2:F) ≠ 0) (hw : J ω = -ω) (hw0 : ω ≠ 0)
    {a b c d : F} (he : ∀ x, a*x + b*J x = c*x + d*J x) : a = c ∧ b = d := by
  have h₁ := he 1
  have h₂ := he ω
  rw [map_one] at h₁
  rw [hw] at h₂
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero h2 hw0)
    linear_combination ω*h₁ + h₂
  · apply mul_left_cancel₀ (mul_ne_zero h2 hw0)
    linear_combination ω*h₁ - h₂

omit [Finite F] in
lemma real_adjoint_form {J : Γ} {ω : F} (h2 : (2:F) ≠ 0) (hw : J ω = -ω)
    (hw0 : ω ≠ 0) {R : F → F} (hr : SelfAdj (realPart J) R) :
    ∃ a v : F, ∀ x, R x = a*x + v*J x := by
  refine ⟨(J (R 1) - J (R ω)/ω)/2, (R 1 - R ω/ω)/2, ?_⟩
  intro x
  have h₁ := hr x 1
  have h₂ := hr x ω
  simp only [realPart, hw, map_one] at h₁ h₂
  field_simp
  linear_combination ω*h₁ - h₂

omit [Finite F] in
lemma real_adjoint_fixed {J : Γ} {ω : F} (hJJ : J*J = 1) (h2 : (2:F) ≠ 0)
    (hw : J ω = -ω) (hw0 : ω ≠ 0) {a v : F}
    (hr : SelfAdj (realPart J) (fun x => a*x + v*J x)) : J a = a := by
  have h := hr 1 ω
  simp only [realPart, map_add, map_mul, jj_apply hJJ, map_one] at h
  rw [hw] at h
  apply mul_left_cancel₀ (mul_ne_zero h2 hw0)
  linear_combination h

lemma coeff_add_fn (i : Γ) (f g : F → F) :
    coeff i (fun x => f x + g x) = coeff i f + coeff i g := map_add (coeff i) f g

lemma coeff_scale_fn (i : Γ) (a : F) (f : F → F) :
    coeff i (fun x => a*f x) = a * coeff i f := map_smul (coeff i) a f

lemma trace_acted_coeff {J S : Γ} (hJJ : J*J = 1) (hJ : J ≠ 1)
    (hS : S ≠ 1) (hsj : S ≠ J) (β x a v : F) :
    coeff S (fun y => tracePart J S β x (a*y + v*J y)) =
      β*x*S a + J β * J x * J (S v) := by
  have hjs : J*S ≠ S := fun h => hJ (mul_right_cancel (h.trans (one_mul S).symm))
  have hsj' : S*J ≠ S := by rwa [gal_comm S J]
  have c1 : coeff S (fun x => x) = 0 := by
    change coeff S (⇑(1:Γ)) = 0
    rw [coeff_gal, ite_eq_right (Ne.symm hS)]
  have c0 (u : F) : coeff S (HMul.hMul u) = 0 := by
    rw [coeff_scale_fn S u (fun x => x), c1, mul_zero]
  have c2 : coeff S (fun x => J (S x)) = 0 := by
    change coeff S (⇑(J*S)) = 0
    rw [coeff_gal, ite_eq_right hjs]
  have c3 : coeff S (fun x => S (J x)) = 0 := by
    change coeff S (⇑(S*J)) = 0
    rw [coeff_gal, ite_eq_right hsj']
  have jsj (x : F) : J (S (J x)) = S x := by rw [gal_swap J S, jj_apply hJJ]
  simp only [tracePart, map_add, map_mul, jsj, jj_apply hJJ,
    coeff_add_fn, coeff_scale_fn, c0, c2, c3, coeff_gal, ite_eq_right (Ne.symm hsj),
    ite_true]
  ring

omit [Finite F] in
lemma adjoint_parts {J S : Γ} {β ω : F} (hJJ : J*J = 1)
    (h2 : (2:F) ≠ 0) (hw : J ω = -ω) (hw0 : ω ≠ 0)
    {R : F → F} (hr : SelfAdj (galProduct J S β ω) R) :
    SelfAdj (realPart J) R ∧ SelfAdj (tracePart J S β) R := by
  have hh (x y : F) :
      realPart J (R x) y = realPart J x (R y) ∧
      tracePart J S β (R x) y = tracePart J S β x (R y) := by
    have h := hr x y
    have hc := congrArg J h
    rw [conj_product hJJ S β ω hw, conj_product hJJ S β ω hw] at hc
    unfold galProduct at h
    constructor
    · apply mul_left_cancel₀ h2
      linear_combination h + hc
    · apply mul_left_cancel₀ (mul_ne_zero h2 hw0)
      linear_combination h - hc
  exact ⟨fun x y => (hh x y).1, fun x y => (hh x y).2⟩

theorem adjoint_form {J S : Γ} {β ω : F} (hJJ : J*J = 1) (hJ : J ≠ 1)
    (hS : S ≠ 1) (hsj : S ≠ J) (h2 : (2:F) ≠ 0) (hβ : β ≠ 0)
    (hw : J ω = -ω) (hw0 : ω ≠ 0) {R : F → F} (hr : SelfAdj (galProduct J S β ω) R) :
    ∃ a v : F, J a = a ∧ S a = a ∧ β*v = J β * J (S v) ∧ ∀ x, R x = a*x + v*J x := by
  obtain ⟨hh,hv⟩ := adjoint_parts hJJ h2 hw hw0 hr
  obtain ⟨a,v,he⟩ := real_adjoint_form h2 hw hw0 hh
  have ha := real_adjoint_fixed hJJ h2 hw hw0 (a := a) (v := v)
    (by rw [← funext he]; exact hh)
  have hx (x : F) : β*a*x + β*v*J x = β*S a*x + J β * J (S v)*J x := by
    have e : (fun y => tracePart J S β (R x) (1*y + 0*J y)) =
        (fun y => tracePart J S β x (a*y + v*J y)) := by
      funext y
      rw [one_mul, zero_mul, add_zero, hv, he]
    have h := congrArg (coeff S) e
    rw [trace_acted_coeff hJJ hJ hS hsj, trace_acted_coeff hJJ hJ hS hsj,
      he, map_zero, map_zero, map_one] at h
    linear_combination h
  obtain ⟨hs,ht⟩ := separate h2 hw hw0 hx
  exact ⟨a,v,ha,(mul_left_cancel₀ hβ hs).symm,ht,he⟩

omit [Finite F] in
theorem form_adjoint {J S : Γ} {β ω : F} (hJJ : J*J = 1)
    (hjs : ∀ x, J (S x) = S (J x)) {a v : F}
    (ha : J a = a) (hs : S a = a) (hv : β*v = J β * J (S v)) :
    SelfAdj (galProduct J S β ω) (fun x => a*x + v*J x) := by
  have hc := congrArg J hv
  simp only [map_mul, jj_apply hJJ] at hc
  intro x y
  have hh : realPart J (a*x+v*J x) y = realPart J x (a*y+v*J y) := by
    simp only [realPart, map_add, map_mul, jj_apply hJJ, ha]
    ring
  rw [galProduct, galProduct, hh]
  congr 2
  simp only [tracePart, map_add, map_mul, hs, ha, jj_apply hJJ, hjs]
  rw [hjs] at hv
  linear_combination (J x*S y - S x*J y)*hv + (x*S (J y) - S (J x)*y)*hc
end BH
