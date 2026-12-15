module
public import BHCoordinates

@[expose] public section

/-!
# The normalized identity in the ambient field

Here J is the involution x ↦ x^Q, S and T are the d and ℓ−d Frobenius maps.
For computational simplicity we double both input maps and quadruple the output
map of the coordinate calculation. No basis or choice of coordinates is needed.
-/

noncomputable section
namespace BH

variable {F : Type*} [Field F]

/-- The multiplication of Feng and Li (2.1), with J x = x^Q and S x = x^(q^d). -/
def product (J S : F →+* F) (β ω x y : F) : F :=
  let z := β * (x * S y + S x * y)
  J x * y + x * J y + ω * (z + J z)

def raw (J S : F →+* F) (x y : F) : F :=
  let z := x * S y + S x * y
  J x * y + x * J y + (z - J z)

theorem product_normalized (J S : F →+* F) (ω : F) (hω : J ω = -ω) (h0 : ω ≠ 0)
    (x y : F) : product J S ω⁻¹ ω x y = raw J S x y := by
  change _ + ω * (ω⁻¹ * _ + J (ω⁻¹ * _)) = _ + (_ - J _)
  rw [map_mul J, map_inv₀, hω, inv_neg, mul_add, mul_inv_cancel_left₀ h0,
    neg_mul, mul_neg, mul_inv_cancel_left₀ h0, sub_eq_add_neg]

/-- A diagonal operation on trace and trace-zero parts. -/
def parts (J U : F →+* F) (a b : F) : F →+ F where
  toFun x := a * (x + J x) + b * U (x - J x)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, map_sub]
    ring

theorem parts_apply (J U : F →+* F) (a b x : F) :
    parts J U a b x = a * (x + J x) + b * U (x - J x) := rfl

theorem parts_injective (J U : F →+* F) (a b : F)
    (h2 : (2 : F) ≠ 0) (hJJ : ∀ x, J (J x) = x) (hJU : ∀ x, J (U x) = U (J x))
    (ha : J a = a) (hb : J b = b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    Function.Injective (parts J U a b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [parts_apply] at hx
  have hplus : J (x + J x) = x + J x := by rw [map_add, hJJ, add_comm]
  have hminus : J (U (x - J x)) = - U (x - J x) := by
    rw [hJU, map_sub, hJJ, ← neg_sub x (J x), map_neg]
  have hy := congrArg J hx
  rw [map_add, map_mul, map_mul, ha, hb, hplus, hminus, map_zero] at hy
  have hp : x + J x = 0 := by
    apply (mul_eq_zero.mp (show 2 * a * (x + J x) = 0 by linear_combination hx + hy)).resolve_left
    exact mul_ne_zero h2 ha0
  have hm : x - J x = 0 := by
    apply U.injective
    rw [map_zero]
    apply (mul_eq_zero.mp (show 2 * b * U (x - J x) = 0 by linear_combination hx - hy)).resolve_left
    exact mul_ne_zero h2 hb0
  exact (mul_eq_zero.mp (show 2 * x = 0 by linear_combination hp + hm)).resolve_left h2

def M (J : F →+* F) (k : F) := parts J (RingHom.id F) 1 k
def N (J : F →+* F) (k ξ : F) := parts J (RingHom.id F) (ξ * k) ξ
def L (J T : F →+* F) (k ξ : F) := parts J T (2 * ξ * k) (-(2 * ξ))

set_option maxHeartbeats 600000 in
theorem raw_identity (J S T : F →+* F) (k ξ : F)
    (hJJ : ∀ x, J (J x) = x) (hJT : ∀ x, J (T x) = T (J x)) (hTS : ∀ x, T (S x) = J x)
    (hJk : J k = k) (hJξ : J ξ = ξ) (hTk : T k * k = -1) (hTξ : T ξ = -ξ)
    (x y : F) :
    L J T k ξ (raw J S x y) = raw J T (M J k x) (N J k ξ y) := by
  have hTJS : ∀ z, T (J (S z)) = z := fun z => by rw [← hJT, hTS, hJJ]
  simp only [M, N, L, parts_apply, raw, RingHom.id_apply, map_add, map_sub, map_mul,
    map_neg, one_mul, hJJ, hJT, hTS, hTJS, hJk, hJξ, hTξ]
  linear_combination
    2 * ξ * ((x - J x) * (T y + T (J y)) - (T x - T (J x)) * (y + J y)) * hTk

theorem trace_isotopy [Finite F] (J S T : F →+* F) (k ξ ω : F)
    (h2 : (2 : F) ≠ 0) (hJJ : ∀ x, J (J x) = x)
    (hJT : ∀ x, J (T x) = T (J x)) (hTS : ∀ x, T (S x) = J x)
    (hJk : J k = k) (hJξ : J ξ = ξ) (hTk : T k * k = -1) (hTξ : T ξ = -ξ)
    (hξ0 : ξ ≠ 0) (hω : J ω = -ω) (hω0 : ω ≠ 0) :
    ∃ m n l : F ≃+ F,
      (∀ x, m x = M J k x) ∧ (∀ x, n x = N J k ξ x) ∧ (∀ x, l x = L J T k ξ x) ∧
      ∀ x y, l (product J S ω⁻¹ ω x y) = product J T ω⁻¹ ω (m x) (n y) := by
  have hk0 : k ≠ 0 := by
    intro hk
    simp [hk] at hTk
  have hM : Function.Injective (M J k) :=
    parts_injective J (RingHom.id F) 1 k h2 hJJ (fun _ => rfl) (map_one J) hJk one_ne_zero hk0
  have hN : Function.Injective (N J k ξ) :=
    parts_injective J (RingHom.id F) (ξ*k) ξ h2 hJJ (fun _ => rfl)
      (by rw [map_mul, hJξ, hJk]) hJξ (mul_ne_zero hξ0 hk0) hξ0
  have hL : Function.Injective (L J T k ξ) :=
    parts_injective J T (2*ξ*k) (-(2*ξ)) h2 hJJ hJT
      (by simp only [map_mul, map_ofNat, hJξ, hJk]) (by simp only [map_neg, map_mul, map_ofNat, hJξ])
      (mul_ne_zero (mul_ne_zero h2 hξ0) hk0) (neg_ne_zero.mpr (mul_ne_zero h2 hξ0))
  refine ⟨AddEquiv.ofBijective _ (Finite.injective_iff_bijective.mp hM),
    AddEquiv.ofBijective _ (Finite.injective_iff_bijective.mp hN),
    AddEquiv.ofBijective _ (Finite.injective_iff_bijective.mp hL),
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro x y
  rw [product_normalized J S ω hω hω0, product_normalized J T ω hω hω0]
  exact raw_identity J S T k ξ hJJ hJT hTS hJk hJξ hTk hTξ x y

#print axioms raw_identity
#print axioms trace_isotopy
end BH
