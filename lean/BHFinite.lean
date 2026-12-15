module
public import BHPowers

@[expose] public section

/-!
# Complementary isotopy for the finite-field Budaghyan–Helleseth product

This file instantiates the ambient-field identities and proves a literal instance
of the negation of the necessity asserted in Theorem 4.1 of Feng and Li.
-/

noncomputable section
namespace BH

variable {F : Type*} [Field F]

/-- The original product, with power exponents written in terms of q, ℓ, d. -/
def bh (q ℓ d : ℕ) (β ω x y : F) : F :=
  let z := β * (x * y^(q^d) + x^(q^d) * y)
  x^(q^ℓ) * y + x * y^(q^ℓ) + ω * (z + z^(q^ℓ))

variable (p : ℕ) [Fact p.Prime] [CharP F p]

def qFrob (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (e i : ℕ) :
    F →+* F := iterateFrobenius F p (e*i)

theorem qFrob_apply (e i : ℕ) (x : F) : qFrob F p e i x = x^((p^e)^i) := by
  rw [qFrob, iterateFrobenius_def, pow_mul]

theorem qFrob_comp (e i j : ℕ) (x : F) :
    qFrob F p e i (qFrob F p e j x) = qFrob F p e (j+i) x := by
  rw [qFrob_apply, qFrob_apply, qFrob_apply, ← pow_mul, pow_add]

theorem product_eq_bh (e ℓ d : ℕ) (β ω x y : F) :
    product (qFrob F p e ℓ) (qFrob F p e d) β ω x y = bh (p^e) ℓ d β ω x y := by
  simp only [bh, product, qFrob_apply]

theorem two_ne_zero (hp : p ≠ 2) : (2 : F) ≠ 0 := by
  intro h
  have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have hgt := (Fact.out : p.Prime).one_lt
  omega

variable [Finite F] [Algebra (ZMod p) F]

/-- Every choice of nonzero trace-zero ω works. No arithmetic restriction mod 4,
and no coprimality assumption, is needed for this identity of products. -/
theorem finite_complement (e ℓ d : ℕ) (hp : p ≠ 2) (he : 0 < e)
    (hl : Even ℓ) (hd : Odd d) (hlt : d < ℓ)
    (hc : Nat.card F = ((p^e)^ℓ)^2) (ω : F) (h0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω) :
    ¬ IsSquare ω⁻¹ ∧ ∃ m n l : F ≃ₗ[ZMod p] F, ∀ x y,
      l (bh (p^e) ℓ d ω⁻¹ ω x y) = bh (p^e) ℓ (ℓ-d) ω⁻¹ ω (m x) (n y) := by
  have hq : Odd (p^e) := (Fact.out : p.Prime).odd_of_ne_two hp |>.pow
  have hq1 := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  have h2 : (2 : F) ≠ 0 := two_ne_zero p hp
  have hu := Nat.Even.sub_odd hlt.le hl hd
  have ns := trace_zero_nonsquare h2 hq hq1 hl hc h0 hω
  refine ⟨fun h => ns (isSquare_inv.mp h), ?_⟩
  obtain ⟨k, ξ, hJk, hJξ, hTk, hTξ, hξ0⟩ := finite_scalars hq hq1 hl hu hc
  let J := qFrob F p e ℓ
  let S := qFrob F p e d
  let T := qFrob F p e (ℓ-d)
  have hJJ : ∀ x, J (J x) = x := by
    intro x
    let _ := Fintype.ofFinite F
    have hx := FiniteField.pow_card x
    rw [← Nat.card_eq_fintype_card, hc, sq, pow_mul] at hx
    simpa only [J, qFrob_apply] using hx
  have hJT : ∀ x, J (T x) = T (J x) := by
    intro x
    simp only [J, T, qFrob_comp, Nat.add_comm]
  have hTS : ∀ x, T (S x) = J x := by
    intro x
    simp only [J, T, S, qFrob_comp, Nat.add_sub_of_le hlt.le]
  obtain ⟨m,n,l,_,_,_,hid⟩ := trace_isotopy J S T k ξ ω h2 hJJ hJT hTS
    (by simpa only [J, qFrob_apply] using hJk)
    (by simpa only [J, qFrob_apply] using hJξ)
    (by simpa only [T, qFrob_apply] using hTk)
    (by simpa only [T, qFrob_apply] using hTξ) hξ0
    (by simpa only [J, qFrob_apply] using hω) h0
  refine ⟨overZMod p m, overZMod p n, overZMod p l, ?_⟩
  intro x y
  change l _ = bh _ _ _ _ _ (m x) (n y)
  simpa only [J, S, T, product_eq_bh] using hid x y

/-- In particular, admissible parameters exist over every field of the stated order. -/
theorem finite_complement_exists (e ℓ d : ℕ) (hp : p ≠ 2) (he : 0 < e)
    (hl : Even ℓ) (hd : Odd d) (hlt : d < ℓ) (hc : Nat.card F = ((p^e)^ℓ)^2) :
    ∃ β ω : F, ¬ IsSquare β ∧ ω ≠ 0 ∧ ω^((p^e)^ℓ) = -ω ∧
      ∃ m n l : F ≃ₗ[ZMod p] F, ∀ x y,
        l (bh (p^e) ℓ d β ω x y) = bh (p^e) ℓ (ℓ-d) β ω (m x) (n y) := by
  have hq : Odd (p^e) := (Fact.out : p.Prime).odd_of_ne_two hp |>.pow
  have hq1 := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨ω,h0,hω⟩ := trace_zero_exists hq.pow (Nat.one_le_pow ℓ _ hq1.le) hc
  obtain ⟨hns,his⟩ := finite_complement p e ℓ d hp he hl hd hlt hc ω h0 hω
  exact ⟨ω⁻¹, ω, hns, h0, hω, his⟩

/-- A counterexample with q = 3, ℓ = 4, d = 1, d' = 3 over an actual Galois field. -/
theorem example_6561 :
    ∃ β ω : GaloisField 3 8, ¬ IsSquare β ∧ ω ≠ 0 ∧ ω^81 = -ω ∧
      ∃ m n l : GaloisField 3 8 ≃ₗ[ZMod 3] GaloisField 3 8, ∀ x y,
        l (bh 3 4 1 β ω x y) = bh 3 4 3 β ω (m x) (n y) := by
  exact finite_complement_exists 3 1 4 1 (by decide) (by decide)
    ⟨2, rfl⟩ ⟨0, rfl⟩ (by decide) (GaloisField.card 3 8 (by decide))

#print axioms finite_complement
#print axioms finite_complement_exists
#print axioms example_6561
end BH
