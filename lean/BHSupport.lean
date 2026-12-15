module
public import BHCoefficients

@[expose] public section

/-! The two allowed Frobenius lags, and support of every linear projection. -/

noncomputable section
open scoped Classical
namespace BH

def allowed {G : Type*} [Group G] (J S i j : G) : Prop :=
  j = J*i ∨ j = S*i ∨ i = S*j

section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)

def realPart (J : Γ) (x y : F) := J x * y + x * J y
def tracePart (J S : Γ) (β x y : F) :=
  let z := β * (x * S y + S x * y)
  z + J z
def galProduct (J S : Γ) (β ω x y : F) :=
  realPart J x y + ω * tracePart J S β x y

lemma gal_comm (g h : Γ) : g*h = h*g := by
  let _ : CommGroup Γ := IsCyclic.commGroup
  exact mul_comm g h

lemma gal_swap (g h : Γ) (x : F) : g (h x) = h (g x) :=
  congrArg (fun u : Γ => u x) (gal_comm g h)

lemma forbidden_outer {J S i j : Γ} (hbad : ¬ allowed J S i j)
    {u v : Γ} (hok : allowed J S u v) :
    entry i j (fun x y => u x * v y) = 0 := by
  rw [entry_outer, coeff_gal, coeff_gal]
  by_cases h : u = i
  · subst u
    have hv : v ≠ j := fun e => hbad (e ▸ hok)
    rw [ite_eq_right hv, mul_zero]
  · rw [ite_eq_right h, zero_mul]

lemma forbidden_product_gal {J S i j : Γ} (hJJ : J*J = 1)
    (hbad : ¬ allowed J S i j) (β ω : F) (g : Γ) :
    entry i j (fun x y => g (galProduct J S β ω x y)) = 0 := by
  have h₁ : allowed J S (g*J) g :=
    Or.inl (by rw [gal_comm g J, ← mul_assoc, hJJ, one_mul])
  have h₂ : allowed J S g (g*J) := Or.inl (gal_comm g J)
  have h₃ (a : Γ) : allowed J S a (a*S) := Or.inr (Or.inl (gal_comm a S))
  have h₄ (a : Γ) : allowed J S (a*S) a := Or.inr (Or.inr (gal_comm a S))
  simp only [galProduct, realPart, tracePart, map_add, map_mul, ← AlgEquiv.mul_apply,
    ← mul_assoc, entry_add, entry_scale]
  rw [forbidden_outer hbad h₁, forbidden_outer hbad h₂,
    forbidden_outer hbad (h₃ g), forbidden_outer hbad (h₄ g),
    forbidden_outer hbad (h₃ (g*J)), forbidden_outer hbad (h₄ (g*J))]
  simp

lemma forbidden_projection {J S i j : Γ} (hJJ : J*J = 1)
    (hbad : ¬ allowed J S i j) (β ω : F) (f : F →ₗ[k] F) :
    entry i j (fun x y => f (galProduct J S β ω x y)) = 0 := by
  have e : (fun x y => f (galProduct J S β ω x y)) =
      ∑ g : Γ, coeff g f • (fun x y => g (galProduct J S β ω x y)) := by
    funext x y
    rw [expand_map]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, map_sum]
  exact Finset.sum_eq_zero (fun g _ => by
    rw [map_smul, forbidden_product_gal hJJ hbad, smul_zero])

omit [Finite F] in
lemma product_swap (J S : Γ) (β ω x y : F) :
    galProduct J S β ω x y = galProduct J S β ω y x := by
  simp only [galProduct, realPart, tracePart, map_add, map_mul]
  ring

omit [Finite F] in
lemma conj_product {J : Γ} (hJJ : J*J = 1) (S : Γ) (β ω : F)
    (hω : J ω = -ω) (x y : F) :
    J (galProduct J S β ω x y) = realPart J x y - ω * tracePart J S β x y := by
  have hJJ' (z : F) : J (J z) = z := by rw [← AlgEquiv.mul_apply, hJJ]; rfl
  have hh : J (realPart J x y) = realPart J x y := by
    simp only [realPart, map_add, map_mul, hJJ']; ring
  have hv : J (tracePart J S β x y) = tracePart J S β x y := by
    let z := β * (x * S y + S x * y)
    change J (z + J z) = z + J z
    rw [map_add, hJJ', add_comm]
  rw [galProduct, map_add, map_mul, hh, hv, hω]
  ring

omit [Finite F] in
/-- Pullbacks of both target coordinates are linear projections of the source. -/
lemma isotopy_projections {J S T : Γ} (hJJ : J*J = 1)
    {β ω β' ω' : F} (h2 : (2:F) ≠ 0) (hw : J ω' = -ω') (hw0 : ω' ≠ 0)
    {M N L : F ≃ₗ[k] F}
    (h : ∀ x y, L (galProduct J S β ω x y) = galProduct J T β' ω' (M x) (N y)) :
    ∃ f₁ f₂ : F →ₗ[k] F,
      (∀ x y, realPart J (M x) (N y) = f₁ (galProduct J S β ω x y)) ∧
      (∀ x y, tracePart J T β' (M x) (N y) = f₂ (galProduct J S β ω x y)) := by
  let L' : F →ₗ[k] F := J.toAlgHom.toLinearMap.comp L.toLinearMap
  refine ⟨(2:F)⁻¹ • (L.toLinearMap+L'), (2*ω')⁻¹ • (L.toLinearMap-L'), ?_, ?_⟩
  · intro x y
    change _ = (2:F)⁻¹ * (L _ + J (L _))
    rw [h, conj_product hJJ T β' ω' hw, galProduct]
    field_simp
    ring
  · intro x y
    change _ = (2*ω')⁻¹ * (L _ - J (L _))
    rw [h, conj_product hJJ T β' ω' hw, galProduct]
    field_simp
    ring
end
end BH
