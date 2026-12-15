module
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Complementary BH isotopy in two coordinates

The normalized coordinates are over K. Here σ and τ are inverse field endomorphisms.
The coefficients r and t stand for ω^(q^d−1) and ω^(q^(ℓ−d)−1), respectively.
The product is divided by 2 on both sides. We also give the undivided form.
-/

noncomputable section
namespace BH

variable {K : Type*} [Field K]

def coordinates (σ : K →+* K) (n r : K) (x y : K × K) : K × K :=
  (x.1 * y.1 - n * x.2 * y.2,
   x.2 * σ y.1 + σ x.1 * y.2 + r * (x.1 * σ y.2 + σ x.2 * y.1))

def left (k : K) (x : K × K) : K × K := (x.1, k * x.2)
def right (k ξ : K) (x : K × K) : K × K := (ξ * k * x.1, ξ * x.2)
def output (τ : K →+* K) (k ξ t : K) (x : K × K) : K × K :=
  (ξ * k * x.1, -(ξ * t) * τ x.2)

/-- Pure coordinate identity. No assumption on cardinality or characteristic is used here. -/
theorem coordinate_identity (σ τ : K →+* K) (n r t k ξ : K)
    (hτσ : ∀ x, τ (σ x) = x) (hk : τ k * k = -1) (hξ : τ ξ = -ξ)
    (hr : τ r * t = -1) (x y : K × K) :
    output τ k ξ t (coordinates σ n r x y) =
      coordinates τ n t (left k x) (right k ξ y) := by
  apply Prod.ext
  · simp only [coordinates, left, right, output]
    ring
  · simp only [coordinates, left, right, output, map_add, map_mul, hξ, hτσ]
    linear_combination
      ξ * (x.2 * τ y.1 - t * τ x.2 * y.1) * hk -
      ξ * (τ x.1 * y.2 + x.2 * τ y.1) * hr

def scale (a : K) (ha : a ≠ 0) : K ≃+ K where
  toFun x := a * x
  invFun y := a⁻¹ * y
  left_inv x := inv_mul_cancel_left₀ ha x
  right_inv y := mul_inv_cancel_left₀ ha y
  map_add' x y := mul_add a x y

def tauEquiv (σ τ : K →+* K) (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x) :
    K ≃+ K where
  toFun := τ
  invFun := σ
  left_inv := hστ
  right_inv := hτσ
  map_add' := map_add τ

/-- All three maps are additive bijections, packaged with the undivided identity. -/
theorem coordinate_isotopy (σ τ : K →+* K) (n r t k ξ : K)
    (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x)
    (hk : τ k * k = -1) (hξ : τ ξ = -ξ) (hξ0 : ξ ≠ 0) (hr : τ r * t = -1) :
    ∃ M N L : (K × K) ≃+ (K × K),
      (∀ x, M x = left k x) ∧ (∀ x, N x = right k ξ x) ∧
      (∀ x, L x = output τ k ξ t x) ∧
      ∀ x y, L (coordinates σ n r x y + coordinates σ n r x y) =
        coordinates τ n t (M x) (N y) + coordinates τ n t (M x) (N y) := by
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hk
  have ht0 : t ≠ 0 := by
    intro h
    simp [h] at hr
  let u := scale (ξ * k) (mul_ne_zero hξ0 hk0)
  let v := scale (-(ξ * t)) (neg_ne_zero.mpr (mul_ne_zero hξ0 ht0))
  let M := AddEquiv.prodCongr (AddEquiv.refl K) (scale k hk0)
  let N := AddEquiv.prodCongr u (scale ξ hξ0)
  let L := AddEquiv.prodCongr u ((tauEquiv σ τ hστ hτσ).trans v)
  refine ⟨M, N, L, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro x y
  rw [map_add]
  have id : L (coordinates σ n r x y) = coordinates τ n t (M x) (N y) :=
    coordinate_identity σ τ n r t k ξ hτσ hk hξ hr x y
  rw [id]

/-- Every additive equivalence in characteristic p is linear over the prime field. -/
def overZMod {A : Type*} [AddCommGroup A] (p : ℕ) [Module (ZMod p) A] (f : A ≃+ A) :
    A ≃ₗ[ZMod p] A where
  toFun := f
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv
  map_add' := map_add f
  map_smul' := ZMod.map_smul f

#print axioms coordinate_identity
#print axioms coordinate_isotopy
#print axioms overZMod
end BH
