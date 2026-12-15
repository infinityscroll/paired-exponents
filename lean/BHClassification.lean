module
public import BHLags

@[expose] public section

/-!
# Isotopy and strong isotopy classification for the BH products

Both directions for all admissible exponents, odd prime powers and parameters.
The input and output bijections are arbitrary prime-field linear equivalences.
-/

noncomputable section
namespace BH

variable {F : Type*} [Field F] [Finite F]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def qAut (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] (e : ℕ) : F ≃ₐ[ZMod p] F :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^e

lemma qAut_apply (e i : ℕ) (x : F) : (qAut F p e ^ i) x = x^((p^e)^i) := by
  rw [qAut, ← pow_mul, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ZMod.card, pow_mul]

lemma qAut_order {e ℓ : ℕ} (he : 0 < e) (hc : Nat.card F = ((p^e)^ℓ)^2) :
    orderOf (qAut F p e) = 2*ℓ := by
  have dim : Module.finrank (ZMod p) F = e*(2*ℓ) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card,
      ZMod.card, ← pow_mul, ← pow_mul] at hc
    have h := Nat.pow_right_injective (Fact.out : p.Prime).two_le hc
    exact h.trans (by ring)
  have ord : orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) = e*(2*ℓ) :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) F).trans dim
  rw [qAut, orderOf_pow_of_dvd he.ne' (by rw [ord]; exact dvd_mul_right _ _), ord,
    Nat.mul_div_cancel_left _ he]

lemma qAut_product (e ℓ d : ℕ) (β ω x y : F) :
    galProduct (qAut F p e ^ ℓ) (qAut F p e ^ d) β ω x y =
      bh (p^e) ℓ d β ω x y := by
  simp only [galProduct, realPart, tracePart, qAut_apply, bh]

variable [CharP F p]

/-- Necessity uses only nonvanishing of the target β and the target ω conditions. -/
theorem bh_linear_necessity (e ℓ d d' : ℕ) (hp : p ≠ 2) (he : 0 < e)
    (hd : admissible ℓ d) (hd' : admissible ℓ d')
    (hc : Nat.card F = ((p^e)^ℓ)^2) (β β' ω ω' : F)
    (hβ' : β' ≠ 0) (hω'0 : ω' ≠ 0) (hω' : ω'^((p^e)^ℓ) = -ω')
    (M N L : F ≃ₗ[ZMod p] F)
    (hi : ∀ x y, L (bh (p^e) ℓ d β ω x y) = bh (p^e) ℓ d' β' ω' (M x) (N y)) :
    (d = d' ∨ d+d' = ℓ) ∧ (M = N → d = d') := by
  by_cases hℓ : 2 < ℓ
  · have h2 : (2:F) ≠ 0 := two_ne_zero p hp
    have facts := lag_facts (qAut_order p he hc) hℓ hd hd'
    have hw : (qAut F p e ^ ℓ) ω' = -ω' := by rw [qAut_apply, hω']
    refine lag_recovery facts (entry_rules (β := β) (ω := ω) (β' := β') (L := L)
      facts.jj h2 hw hω'0 ?_) h2 hβ'
    simpa only [qAut_product] using hi
  · obtain ⟨h₁,h₂,_⟩ := hd
    obtain ⟨h₃,h₄,_⟩ := hd'
    have h : d = d' := by omega
    exact ⟨Or.inl h, fun _ => h⟩

/-- Strong isotopy is equivalent to equality of the exponents. -/
theorem bh_strong_iff (e ℓ d d' : ℕ) (hp : p ≠ 2) (he : 0 < e)
    (hd : admissible ℓ d) (hd' : admissible ℓ d')
    (hc : Nat.card F = ((p^e)^ℓ)^2) (β β' ω ω' : F)
    (hβ : ¬ IsSquare β) (hβ' : ¬ IsSquare β')
    (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω)
    (hω'0 : ω' ≠ 0) (hω' : ω'^((p^e)^ℓ) = -ω') :
    (∃ M L : F ≃ₗ[ZMod p] F, ∀ x y,
      L (bh (p^e) ℓ d β ω x y) = bh (p^e) ℓ d' β' ω' (M x) (M y)) ↔
    d = d' := by
  constructor
  · rintro ⟨M,L,h⟩
    exact (bh_linear_necessity p e ℓ d d' hp he hd hd' hc β β' ω ω'
      (nonsquare_ne_zero hβ') hω'0 hω' M M L h).2 rfl
  · intro h
    subst d'
    obtain ⟨hd0,hdlt,hg,hodd⟩ := hd
    exact change_parameters p e ℓ d hp he (by omega) hg hodd hc
      β β' ω ω' hβ hβ' hω0 hω hω'0 hω'

/-- Ordinary isotopy is equivalent to equality or complementarity. -/
theorem bh_isotopy_iff (e ℓ d d' : ℕ) (hp : p ≠ 2) (he : 0 < e)
    (hd : admissible ℓ d) (hd' : admissible ℓ d')
    (hc : Nat.card F = ((p^e)^ℓ)^2) (β β' ω ω' : F)
    (hβ : ¬ IsSquare β) (hβ' : ¬ IsSquare β')
    (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω)
    (hω'0 : ω' ≠ 0) (hω' : ω'^((p^e)^ℓ) = -ω') :
    (∃ M N L : F ≃ₗ[ZMod p] F, ∀ x y,
      L (bh (p^e) ℓ d β ω x y) = bh (p^e) ℓ d' β' ω' (M x) (N y)) ↔
    d = d' ∨ d+d' = ℓ := by
  constructor
  · rintro ⟨M,N,L,h⟩
    exact (bh_linear_necessity p e ℓ d d' hp he hd hd' hc β β' ω ω'
      (nonsquare_ne_zero hβ') hω'0 hω' M N L h).1
  · rintro (h|h)
    · obtain ⟨M,L,hML⟩ := (bh_strong_iff p e ℓ d d' hp he hd hd' hc
        β β' ω ω' hβ hβ' hω0 hω hω'0 hω').mpr h
      exact ⟨M,M,L,hML⟩
    · obtain ⟨_, hlt, hg, ho⟩ := hd
      obtain ⟨_, _, _, ho'⟩ := hd'
      rw [Nat.odd_iff] at ho ho'
      have hl : Even ℓ := by rw [Nat.even_iff]; omega
      have hdodd : Odd d := by rw [Nat.odd_iff]; omega
      rw [show d' = ℓ-d by omega]
      exact finite_complement_all p e ℓ d hp he hl hdodd hlt hg hc
        β β' ω ω' hβ hβ' hω0 hω hω'0 hω'

#print axioms bh_linear_necessity
#print axioms bh_strong_iff
#print axioms bh_isotopy_iff
end BH
