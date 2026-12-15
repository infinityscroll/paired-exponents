module
public import BHParameters

@[expose] public section

/-! Commutativity, distributivity and absence of zero divisors for the original products. -/

noncomputable section
namespace BH

variable {F : Type*} [Field F]

lemma fixed_power {x : F} {a : ℕ} (ha : 1 ≤ a) (hx : x ≠ 0) (h : x^a = x) :
    x^(a-1) = 1 := by
  apply mul_right_cancel₀ hx
  rw [← pow_succ, Nat.sub_add_cancel ha, h, one_mul]

lemma fixed_square [Finite F] {Q : ℕ} (hQ : Odd Q) (hQ1 : 1 ≤ Q)
    (hc : Nat.card F = Q^2) (hchar : ringChar F ≠ 2) {x : F} (h : x^Q = x) :
    IsSquare x := by
  by_cases hx : x = 0
  · rw [hx]; exact IsSquare.zero
  let _ := Fintype.ofFinite F
  apply (FiniteField.isSquare_iff hchar hx).mpr
  obtain ⟨u,hu⟩ := hQ.add_one
  have hh : Fintype.card F / 2 = (Q-1)*u := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hchar),
      ← Nat.card_eq_fintype_card, hc, sq_sub_one_nat hQ, hu]
    ring
  rw [hh, pow_mul, fixed_power hQ1 hx h, one_pow]

lemma no_common_skew [Finite F] {q ℓ d : ℕ} (h2 : (2 : F) ≠ 0) (hq : Odd q) (hq1 : 1 ≤ q)
    (hg : Nat.Coprime d ℓ) (hpar : Odd (d+ℓ)) (hc : Nat.card F = (q^ℓ)^2)
    {x : F} (hx : x ≠ 0) (hJ : x^(q^ℓ) = -x) (hS : x^(q^d) = -x) : False := by
  have hfix : x^(q^(d+ℓ)) = x := by
    rw [pow_add, pow_mul, hS, (hq.pow (n := ℓ)).neg_pow, hJ, neg_neg]
  have hpow := fixed_power (Nat.one_le_pow (d+ℓ) q hq1) hx hfix
  let _ := Fintype.ofFinite F
  have hfull := FiniteField.pow_card_sub_one_eq_one x hx
  rw [← Nat.card_eq_fintype_card, hc, ← pow_mul] at hfull
  have hcop : (d+ℓ).Coprime (ℓ*2) :=
    (Nat.coprime_add_self_left.mpr hg).mul_right (Nat.coprime_two_right.mpr hpar)
  have hgcd := pow_gcd_eq_one.mpr ⟨hpow,hfull⟩
  rw [Nat.pow_sub_one_gcd_pow_sub_one, hcop.gcd_eq_one, pow_one] at hgcd
  have hxq : x^q = x := by
    calc
      x^q = x^(q-1)*x := by rw [← pow_succ, Nat.sub_add_cancel hq1]
      _ = x := by rw [hgcd, one_mul]
  rw [fixed_tower x q hxq ℓ] at hJ
  exact (mul_ne_zero h2 hx) (by linear_combination hJ)

lemma zero_parts (J S : F →+* F) (h2 : (2 : F) ≠ 0) (hJJ : ∀ x, J (J x) = x)
    {β ω x y : F} (hω0 : ω ≠ 0) (hω : J ω = -ω) (h : product J S β ω x y = 0) :
    J x * y + x * J y = 0 ∧
    β * (x * S y + S x * y) + J (β * (x * S y + S x * y)) = 0 := by
  let a := J x * y + x * J y
  let z := β * (x * S y + S x * y)
  let b := z + J z
  have ha : J a = a := by dsimp [a]; rw [map_add, map_mul, map_mul, hJJ, hJJ, add_comm]
  have hb : J b = b := by change J (z + J z) = _; rw [map_add, hJJ, add_comm]
  change a + ω * b = 0 at h
  have h' := congrArg J h
  rw [map_add, map_mul, ha, hb, hω, map_zero] at h'
  have ha0 : a = 0 := (mul_eq_zero.mp (show 2*a = 0 by linear_combination h + h')).resolve_left h2
  rw [ha0, zero_add] at h
  exact ⟨ha0, (mul_eq_zero.mp h).resolve_left hω0⟩

variable (p : ℕ) [Fact p.Prime] [CharP F p] [Finite F]

theorem bh_no_zero_divisors (e ℓ d : ℕ) (hp : p ≠ 2) (hg : Nat.Coprime d ℓ)
    (hpar : Odd (d+ℓ)) (hc : Nat.card F = ((p^e)^ℓ)^2) (β ω : F)
    (hβ : ¬ IsSquare β) (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : bh (p^e) ℓ d β ω x y ≠ 0 := by
  intro h
  let q := p^e
  let J := qFrob F p e ℓ
  let S := qFrob F p e d
  have hq : Odd q := (Fact.out : p.Prime).odd_of_ne_two hp |>.pow
  have hq1 : 1 ≤ q := Nat.one_le_pow e p (Fact.out : p.Prime).pos
  have h2 : (2:F) ≠ 0 := two_ne_zero p hp
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp
  have hJ : ∀ z, J z = z^(q^ℓ) := qFrob_apply p e ℓ
  have hS : ∀ z, S z = z^(q^d) := qFrob_apply p e d
  have hJJ : ∀ z, J (J z) = z := j_involution p e ℓ hc
  have hJS : ∀ z, J (S z) = S (J z) := by
    intro z
    simp only [J, S, qFrob_comp, Nat.add_comm]
  have hJω : J ω = -ω := (hJ _).trans hω
  let t := y/x
  have ht : t ≠ 0 := div_ne_zero hy hx
  have he : y = x*t := (mul_div_cancel₀ y hx).symm
  rw [← product_eq_bh p, he] at h
  obtain ⟨ha,hb⟩ := zero_parts J S h2 hJJ hω0 hJω h
  rw [map_mul] at ha
  have hJx : J x ≠ 0 := by rw [hJ]; exact pow_ne_zero _ hx
  have hSx : S x ≠ 0 := by rw [hS]; exact pow_ne_zero _ hx
  have hJt : J t = -t := by
    apply eq_neg_of_add_eq_zero_right
    apply (mul_eq_zero.mp (show x * J x * (t + J t) = 0 by linear_combination ha)).resolve_left
    exact mul_ne_zero hx hJx
  have hn : S t + t ≠ 0 := by
    intro hsum
    have hSt := eq_neg_of_add_eq_zero_left hsum
    exact no_common_skew h2 hq hq1 hg hpar hc ht ((hJ t).symm.trans hJt) ((hS t).symm.trans hSt)
  have hskew : J (S t + t) = -(S t + t) := by rw [map_add, hJS, hJt, map_neg]; ring
  let w := β * (x * S x)
  have hz : β * (x * S (x*t) + S x * (x*t)) = w * (S t + t) := by
    dsimp [w]; rw [map_mul]; ring
  rw [hz, map_mul, hskew] at hb
  have hw : J w = w := by
    apply mul_right_cancel₀ hn
    linear_combination -hb
  have hsq : IsSquare w := fixed_square hq.pow (Nat.one_le_pow ℓ q hq1) hc hchar
    ((hJ w).symm.trans hw)
  have hsq' : IsSquare (x * S x) := by
    rw [hS, mul_comm, ← pow_succ]
    exact hq.pow.add_one.isSquare_pow _
  have hdiv := hsq.div hsq'
  rw [show w = β * (x * S x) by rfl, mul_div_cancel_right₀ _ (mul_ne_zero hx hSx)] at hdiv
  exact hβ hdiv

/-- The multiplication axioms on the given finite additive group. -/
def CommPresemifield (op : F → F → F) : Prop :=
  (∀ x y, op x y = op y x) ∧
  (∀ x y z, op x (y+z) = op x y + op x z) ∧
  (∀ x y z, op (x+y) z = op x z + op y z) ∧
  (∀ x y, x ≠ 0 → y ≠ 0 → op x y ≠ 0)

theorem bh_presemifield (e ℓ d : ℕ) (hp : p ≠ 2) (hg : Nat.Coprime d ℓ)
    (hpar : Odd (d+ℓ)) (hc : Nat.card F = ((p^e)^ℓ)^2) (β ω : F)
    (hβ : ¬ IsSquare β) (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω) :
    CommPresemifield (bh (p^e) ℓ d β ω) := by
  refine ⟨?_, ?_, ?_, bh_no_zero_divisors p e ℓ d hp hg hpar hc β ω hβ hω0 hω⟩
  all_goals
    intros
    simp only [← product_eq_bh p, product, map_add, map_mul]
    ring

#print axioms bh_no_zero_divisors
#print axioms bh_presemifield
end BH
