module
public import BHCounterexample

@[expose] public section

/-!
# Frobenius coefficients

Over finite fields k ⊆ F every k-linear endomorphism of F is a unique F-linear
combination of the elements of Gal(F/k).  For convenience we extend coefficient
extraction F-linearly from additive functions to all functions.  No choice made
in extending it affects its values on linear or bilinear expressions.
-/

noncomputable section
open Module
open scoped Classical
namespace BH

section
variable (k F : Type*) [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)

def galBasis : Basis Γ F (F →ₗ[k] F) :=
  basisOfLinearIndependentOfCardEqFinrank
    ((linearIndependent_algHom_toLinearMap k F F).comp _ AlgEquiv.coe_toAlgHom_injective)
    (by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_linearMap_self])

lemma galBasis_apply (i : Γ) (x : F) : galBasis k F i x = i x := by
  rw [galBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

omit [Finite F] in
def linearAsFn : (F →ₗ[k] F) →ₗ[F] (F → F) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite F] in
lemma linearAsFn_ker : (linearAsFn k F).ker = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro f g h
  exact LinearMap.ext (congrFun h)

variable {k F}

def coeff (i : Γ) : (F → F) →ₗ[F] F :=
  ((galBasis k F).coord i).comp (linearAsFn k F).leftInverse

lemma coeff_map (i : Γ) (f : F →ₗ[k] F) :
    coeff i (⇑f) = (galBasis k F).repr f i := by
  change (galBasis k F).coord i ((linearAsFn k F).leftInverse (linearAsFn k F f)) = _
  rw [LinearMap.leftInverse_apply_of_inj (linearAsFn_ker k F), Basis.coord_apply]

lemma coeff_gal (i g : Γ) : coeff i (⇑g) = if g = i then 1 else 0 := by
  have e : ⇑g = ⇑(galBasis k F g) := funext (fun x => (galBasis_apply k F g x).symm)
  rw [e, coeff_map, Basis.repr_self, Finsupp.single_apply]

lemma expand_map (f : F →ₗ[k] F) (x : F) :
    f x = ∑ i : Γ, coeff i (⇑f) * i x := by
  have h := congrArg (fun h : F →ₗ[k] F => h x) ((galBasis k F).sum_repr f).symm
  simpa only [coeff_map, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, galBasis_apply] using h

lemma coeff_post (f : F →ₗ[k] F) (g i : Γ) :
    coeff (g * i) (fun x => g (f x)) = g (coeff i (⇑f)) := by
  have e : (fun x => g (f x)) = ∑ h : Γ, g (coeff h (⇑f)) • (⇑(g*h)) := by
    funext x
    rw [expand_map f x, map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AlgEquiv.mul_apply, map_mul]
  rw [e, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, coeff_gal, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro h _ hh
    rw [map_smul, coeff_gal, ite_eq_right (mt mul_left_cancel hh), smul_zero]
  · simp

lemma coeff_post_neg (f : F →ₗ[k] F) (g i : Γ) :
    coeff i (fun x => g (f x)) = g (coeff (g⁻¹ * i) (⇑f)) := by
  simpa only [mul_inv_cancel_left] using coeff_post f g (g⁻¹ * i)

/-- Coefficients in both variables. This functional is defined on all functions. -/
def entry (i j : Γ) : (F → F → F) →ₗ[F] F where
  toFun A := coeff i (fun x => coeff j (A x))
  map_add' A B := by
    change coeff i (fun x => coeff j (A x + B x)) = _
    simp only [map_add]
    exact map_add (coeff i) (fun x => coeff j (A x)) (fun x => coeff j (B x))
  map_smul' a A := by
    change coeff i (fun x => coeff j (a • A x)) = _
    simp only [map_smul]
    exact map_smul (coeff i) a (fun x => coeff j (A x))

lemma entry_apply (i j : Γ) (A : F → F → F) :
    entry i j A = coeff i (fun x => coeff j (A x)) := rfl

lemma entry_outer (i j : Γ) (u v : F → F) :
    entry i j (fun x y => u x * v y) = coeff i u * coeff j v := by
  rw [entry_apply]
  have h : (fun x => coeff j (fun y => u x * v y)) = coeff j v • u := by
    funext x
    change coeff j (u x • v) = coeff j v * u x
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [h, map_smul, smul_eq_mul, mul_comm]

lemma entry_add (i j : Γ) (A B : F → F → F) :
    entry i j (fun x y => A x y + B x y) = entry i j A + entry i j B := map_add (entry i j) A B

lemma entry_scale (i j : Γ) (a : F) (A : F → F → F) :
    entry i j (fun x y => a * A x y) = a * entry i j A := map_smul (entry i j) a A

lemma entry_eq_zero_iff (A : F → F → F) (hx : ∀ x, ∃ f : F →ₗ[k] F, A x = ⇑f)
    (hy : ∀ y, ∃ f : F →ₗ[k] F, (fun x => A x y) = ⇑f)
    (hzero : ∀ i j : Γ, entry i j A = 0) (x y : F) : A x y = 0 := by
  have expansion : ∀ a, A a y = ∑ j : Γ, coeff j (A a) * j y := by
    intro a
    obtain ⟨f, hf⟩ := hx a
    rw [hf]
    exact expand_map f y
  have hy' : (fun a => A a y) = ∑ j : Γ, j y • (fun a => coeff j (A a)) := by
    funext a
    rw [expansion]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨f, hf⟩ := hy y
  have hf0 (i : Γ) : coeff i (⇑f) = 0 := by
    rw [← hf, hy', map_sum]
    exact Finset.sum_eq_zero (fun j _ => by rw [map_smul, ← entry_apply, hzero, smul_zero])
  change (fun a => A a y) x = 0
  rw [hf, expand_map]
  simp [hf0]
end
end BH
