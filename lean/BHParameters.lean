module
public import BHFinite
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Normalizing arbitrary nonsquare and trace-zero parameters by a strong isotopy. -/

noncomputable section
namespace BH

variable {F : Type*} [Field F]

lemma gcd_plus {q d ℓ : ℕ} (hq : Odd q) (hg : Nat.Coprime d ℓ) (hpar : Odd (d+ℓ)) :
    Nat.gcd (q^d+1) (q^ℓ+1) = 2 := by
  let g := Nat.gcd (q^d+1) (q^ℓ+1)
  have hl : g ∣ q^d + 1 := Nat.gcd_dvd_left _ _
  have hr : g ∣ q^ℓ + 1 := Nat.gcd_dvd_right _ _
  have hg2 : g ∣ q^2 - 1 := by
    have h := Nat.dvd_gcd
      (show g ∣ q^(d*2)-1 by
        rw [pow_mul, sq_sub_one_nat hq.pow]
        exact hl.trans (dvd_mul_left _ _))
      (show g ∣ q^(ℓ*2)-1 by
        rw [pow_mul, sq_sub_one_nat hq.pow]
        exact hr.trans (dvd_mul_left _ _))
    rwa [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_right, hg.gcd_eq_one, one_mul] at h
  have ht : ∀ i, Even i → g ∣ q^i+1 → g ∣ 2 := by
    rintro i ⟨a, ha⟩ hi
    have hm : g ∣ q^i-1 := by
      rw [ha, ← two_mul, pow_mul]
      exact hg2.trans (Nat.sub_one_dvd_pow_sub_one _ _)
    have hx : 1 ≤ q^i := Nat.one_le_pow i q (by obtain ⟨u,hu⟩ := hq; omega)
    have ht := Nat.dvd_sub hi hm
    rwa [show q^i+1-(q^i-1) = 2 by omega] at ht
  apply Nat.dvd_antisymm
  · have hor : Even d ∨ Even ℓ := by
      rw [Nat.odd_iff] at hpar
      rw [Nat.even_iff, Nat.even_iff]
      omega
    exact hor.elim (fun h => ht d h hl) (fun h => ht ℓ h hr)
  · exact Nat.dvd_gcd hq.pow.add_one.two_dvd hq.pow.add_one.two_dvd

lemma nonsquare_ne_zero {a : F} (ha : ¬ IsSquare a) : a ≠ 0 := by
  intro h
  exact ha (h.symm ▸ IsSquare.zero)

lemma ratio_square [Finite F] (hchar : ringChar F ≠ 2) {a b : F}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a/b) := by
  let _ := Fintype.ofFinite F
  have ha0 := nonsquare_ne_zero ha
  have hb0 := nonsquare_ne_zero hb
  have hpa := (FiniteField.pow_dichotomy hchar ha0).resolve_left
    (mt (FiniteField.isSquare_iff hchar ha0).mpr ha)
  have hpb := (FiniteField.pow_dichotomy hchar hb0).resolve_left
    (mt (FiniteField.isSquare_iff hchar hb0).mpr hb)
  apply (FiniteField.isSquare_iff hchar (div_ne_zero ha0 hb0)).mpr
  rw [div_pow, hpa, hpb, div_self (neg_ne_zero.mpr one_ne_zero)]

/-- Solve β' v^(D+1) = c β with c fixed by J. -/
theorem solve_coefficient [Finite F] {D Q : ℕ}
    (hchar : ringChar F ≠ 2) (hQ : 1 < Q) (hg : Nat.gcd (D+1) (Q+1) = 2)
    (J : F →+* F) (hJ : ∀ x, J x = x^Q) (hJJ : ∀ x, J (J x) = x)
    {β β' : F} (hβ : ¬ IsSquare β) (hβ' : ¬ IsSquare β') :
    ∃ v c : F, v ≠ 0 ∧ c ≠ 0 ∧ J c = c ∧ β' * v^(D+1) = c * β := by
  obtain ⟨z, hz⟩ := (ratio_square hchar hβ hβ').exists_sq
  have hz0 : z ≠ 0 := by
    intro h
    have hn := div_ne_zero (nonsquare_ne_zero hβ) (nonsquare_ne_zero hβ')
    simp [hz, h] at hn
  obtain ⟨r, _, hr⟩ := Nat.exists_mul_mod_eq_gcd (n := D+1) (k := Q+1) (by omega)
  let s := (D+1)*r / (Q+1)
  have he : r*(D+1) = 2+(Q+1)*s := by
    have hm := Nat.mod_add_div ((D+1)*r) (Q+1)
    rw [hr, hg] at hm
    rw [Nat.mul_comm r (D+1)]
    exact hm.symm
  refine ⟨z^r, (z^(Q+1))^s, pow_ne_zero _ hz0, pow_ne_zero _ (pow_ne_zero _ hz0), ?_, ?_⟩
  · rw [map_pow, pow_succ, ← hJ, map_mul, hJJ, mul_comm]
  · rw [← pow_mul, he, pow_add, pow_mul, ← hz]
    calc
      _ = (z^(Q+1))^s * (β' * (β/β')) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ (nonsquare_ne_zero hβ')]

/-- A second coordinate change independent of the exponent map. -/
theorem parameter_identity (J S : F →+* F) (β β' ω ω' v c : F)
    (hJJ : ∀ x, J (J x) = x) (h2 : (2:F) ≠ 0)
    (hω0 : ω ≠ 0) (hω : J ω = -ω) (hc : J c = c)
    (hv : β' * (v * S v) = c * β) (x y : F) :
    parts J (RingHom.id F) (J v * v / 2) (c * ω' / (2 * ω)) (product J S β ω x y) =
      product J S β' ω' (v*x) (v*y) := by
  have hz : β' * (v*x * S (v*y) + S (v*x) * (v*y)) = c * (β * (x*S y + S x*y)) := by
    rw [map_mul, map_mul]
    linear_combination (x*S y + S x*y) * hv
  simp only [parts_apply, product, RingHom.id_apply, hz]
  simp only [map_add, map_mul, hJJ, hω, hc]
  field_simp
  ring

variable (p : ℕ) [Fact p.Prime] [CharP F p] [Finite F] [Algebra (ZMod p) F]

omit [Algebra (ZMod p) F] in
theorem j_involution (e ℓ : ℕ) (hc : Nat.card F = ((p^e)^ℓ)^2) (x : F) :
    qFrob F p e ℓ (qFrob F p e ℓ x) = x := by
  let _ := Fintype.ofFinite F
  have hx := FiniteField.pow_card x
  rw [← Nat.card_eq_fintype_card, hc, sq, pow_mul] at hx
  simpa only [qFrob_apply] using hx

/-- Strong isotopy for equal exponents, including odd ℓ. -/
theorem change_parameters (e ℓ d : ℕ) (hp : p ≠ 2) (he : 0 < e)
    (hl : 0 < ℓ) (hg : Nat.Coprime d ℓ) (hpar : Odd (d+ℓ))
    (hc : Nat.card F = ((p^e)^ℓ)^2) (β β' ω ω' : F)
    (hβ : ¬ IsSquare β) (hβ' : ¬ IsSquare β')
    (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω)
    (hω'0 : ω' ≠ 0) (hω' : ω'^((p^e)^ℓ) = -ω') :
    ∃ m l : F ≃ₗ[ZMod p] F, ∀ x y,
      l (bh (p^e) ℓ d β ω x y) = bh (p^e) ℓ d β' ω' (m x) (m y) := by
  let J := qFrob F p e ℓ
  let S := qFrob F p e d
  have hJ : ∀ x, J x = x^((p^e)^ℓ) := qFrob_apply p e ℓ
  have hJJ : ∀ x, J (J x) = x := j_involution p e ℓ hc
  have h2 : (2:F) ≠ 0 := two_ne_zero p hp
  have hq : Odd (p^e) := (Fact.out : p.Prime).odd_of_ne_two hp |>.pow
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp
  have hQ := Nat.one_lt_pow hl.ne' (Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt)
  obtain ⟨v,c,hv0,hc0,hjc,hv⟩ := solve_coefficient hchar hQ (gcd_plus hq hg hpar) J hJ hJJ hβ hβ'
  have hjw : J ω = -ω := (hJ _).trans hω
  have hjw' : J ω' = -ω' := (hJ _).trans hω'
  have hv' : β' * (v * S v) = c * β := by
    simpa only [S, qFrob_apply, pow_succ, mul_comm v] using hv
  let a := J v * v / 2
  let b := c * ω' / (2 * ω)
  have ha : J a = a := by simp only [a, map_div₀, map_mul, hJJ, map_ofNat, mul_comm v]
  have hb : J b = b := by
    simp only [b, map_div₀, map_mul, hjc, hjw, hjw', map_ofNat, mul_neg, neg_div_neg_eq]
  have hjv0 : J v ≠ 0 := by rw [hJ]; exact pow_ne_zero _ hv0
  have ha0 : a ≠ 0 := div_ne_zero (mul_ne_zero hjv0 hv0) h2
  have hb0 : b ≠ 0 := div_ne_zero (mul_ne_zero hc0 hω'0) (mul_ne_zero h2 hω0)
  have hi := parts_injective J (RingHom.id F) a b h2 hJJ (fun _ => rfl) ha hb ha0 hb0
  let l := AddEquiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  refine ⟨overZMod p (scale v hv0), overZMod p l, ?_⟩
  intro x y
  rw [← product_eq_bh p, ← product_eq_bh p]
  exact parameter_identity J S β β' ω ω' v c hJJ h2 hω0 hjw hjc hv' x y

/-- Complementary-exponent isotopy with *all* choices of the two parameters allowed. -/
theorem finite_complement_all (e ℓ d : ℕ) (hp : p ≠ 2) (he : 0 < e)
    (hl : Even ℓ) (hd : Odd d) (hlt : d < ℓ) (hg : Nat.Coprime d ℓ)
    (hc : Nat.card F = ((p^e)^ℓ)^2) (β β' ω ω' : F)
    (hβ : ¬ IsSquare β) (hβ' : ¬ IsSquare β')
    (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω)
    (hω'0 : ω' ≠ 0) (hω' : ω'^((p^e)^ℓ) = -ω') :
    ∃ m n l : F ≃ₗ[ZMod p] F, ∀ x y,
      l (bh (p^e) ℓ d β ω x y) = bh (p^e) ℓ (ℓ-d) β' ω' (m x) (n y) := by
  obtain ⟨hns,m,n,l,h⟩ := finite_complement p e ℓ d hp he hl hd hlt hc ω hω0 hω
  have hl0 : 0 < ℓ := by omega
  obtain ⟨m₁,l₁,h₁⟩ := change_parameters p e ℓ d hp he hl0 hg (hd.add_even hl) hc
    β ω⁻¹ ω ω hβ hns hω0 hω hω0 hω
  have hg' := (Nat.coprime_self_sub_left hlt.le).mpr hg
  have hd' := Nat.Even.sub_odd hlt.le hl hd
  obtain ⟨m₂,l₂,h₂⟩ := change_parameters p e ℓ (ℓ-d) hp he hl0 hg' (hd'.add_even hl) hc
    ω⁻¹ β' ω ω' hns hβ' hω0 hω hω'0 hω'
  refine ⟨(m₁.trans m).trans m₂, (m₁.trans n).trans m₂, (l₁.trans l).trans l₂, ?_⟩
  intro x y
  simp only [LinearEquiv.trans_apply, h₁, h, h₂]

#print axioms change_parameters
#print axioms finite_complement_all
end BH
