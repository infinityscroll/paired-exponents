module
public import BHAdjoint

@[expose] public section

/-! Finite-field data for the adjoint calculation. -/
noncomputable section
namespace BH
variable {F : Type*} [Field F] [Finite F]

lemma fixed_composite {q ℓ d : ℕ} (hq : 1 ≤ q) (hg : Nat.Coprime d ℓ)
    (hodd : Odd (d+ℓ)) (hc : Nat.card F = (q^ℓ)^2)
    {x : F} (h : x^(q^(d+ℓ)) = x) : x^q = x := by
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega)]
  have hpow := fixed_power (Nat.one_le_pow _ _ hq) hx h
  let _ := Fintype.ofFinite F
  have hfull := FiniteField.pow_card_sub_one_eq_one x hx
  rw [← Nat.card_eq_fintype_card, hc, ← pow_mul] at hfull
  have hcop : (d+ℓ).Coprime (ℓ*2) :=
    (Nat.coprime_add_self_left.mpr hg).mul_right (Nat.coprime_two_right.mpr hodd)
  have hgcd := pow_gcd_eq_one.mpr ⟨hpow,hfull⟩
  rw [Nat.pow_sub_one_gcd_pow_sub_one, hcop.gcd_eq_one, pow_one] at hgcd
  calc
    x^q = x^(q-1)*x := by rw [← pow_succ, Nat.sub_add_cancel hq]
    _ = x := by rw [hgcd, one_mul]

lemma exists_skew_coefficient {q ℓ d : ℕ} (hq : 1 < q) (hg : Nat.Coprime d ℓ)
    (hodd : Odd (d+ℓ)) (hc : Nat.card F = (q^ℓ)^2) {β : F} (hβ : β ≠ 0) :
    ∃ v : F, v ≠ 0 ∧ β*v = β^(q^ℓ) * (v^(q^d))^(q^ℓ) := by
  have hcop : (d+ℓ).Coprime (ℓ*2) :=
    (Nat.coprime_add_self_left.mpr hg).mul_right (Nat.coprime_two_right.mpr hodd)
  let a := q^(d+ℓ) - 1
  let m := q^(ℓ*2) - 1
  have hgm : Nat.gcd a m = q-1 := by
    unfold a m
    exact (Nat.pow_sub_one_gcd_pow_sub_one _ _ _).trans (by rw [hcop.gcd_eq_one, pow_one])
  have hm : Nat.gcd a m < m := by
    have htwo := Finite.one_lt_card (α := F)
    rw [hc, ← pow_mul] at htwo
    have hl : ℓ ≠ 0 := by intro h; simp [h] at htwo
    have hh := Nat.pow_lt_pow_right hq (show 1 < ℓ*2 by omega)
    rw [pow_one] at hh
    rw [hgm]
    unfold m
    omega
  obtain ⟨r,_,hr⟩ := Nat.exists_mul_mod_eq_gcd (n := a) (k := m) hm
  have he : a*r = q-1 + m*(a*r/m) := by
    rw [← hgm, ← hr]
    exact (Nat.mod_add_div _ _).symm
  obtain ⟨u,hu⟩ := Nat.sub_one_dvd_pow_sub_one q ℓ
  let v := (β⁻¹)^(r*u)
  have hv : v ≠ 0 := pow_ne_zero _ (inv_ne_zero hβ)
  let _ := Fintype.ofFinite F
  have hf : (β⁻¹)^m = 1 := by
    have e : m = Fintype.card F - 1 := by rw [← Nat.card_eq_fintype_card, hc, ← pow_mul]
    rw [e]
    exact FiniteField.pow_card_sub_one_eq_one _ (inv_ne_zero hβ)
  have hv' : v^a = (β⁻¹)^(q^ℓ-1) := by
    unfold v
    rw [← pow_mul, show r*u*a = a*r*u by ring, he, pow_mul, pow_add,
      pow_mul, hf, one_pow, mul_one, ← pow_mul, ← hu]
  have h1 := Nat.one_le_pow (d+ℓ) q hq.le
  have hq1 := Nat.one_le_pow ℓ q hq.le
  refine ⟨v,hv,?_⟩
  rw [← pow_mul, ← pow_add, show q^(d+ℓ) = a+1 from (Nat.sub_add_cancel h1).symm,
    pow_succ, hv', inv_pow, ← mul_assoc]
  congr 1
  apply mul_right_cancel₀ (pow_ne_zero (q^ℓ-1) hβ)
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hβ), mul_one, mul_comm, ← pow_succ,
    Nat.sub_add_cancel hq1]

variable {k : Type*} [Field k] [Algebra k F]
local notation "Γ" => (F ≃ₐ[k] F)

/-- The field hypotheses used after passing to the q-Frobenius automorphism g. -/
structure BHData (g J S : Γ) (β ω : F) (q : ℕ) : Prop where
  two : (2:F) ≠ 0
  q1 : 1 < q
  odd : Odd q
  char : ringChar F ≠ 2
  dvd : q^2 - 1 ∣ Nat.card F - 1
  gpow : ∀ x, g x = x^q
  beta : β ≠ 0
  omega : ω ≠ 0
  jw : J ω = -ω
  j : J ≠ 1
  s : S ≠ 1
  sj : S ≠ J
  jj : J*J = 1
  fix : ∀ x, J (S x) = x → g x = x
  small : ∀ x, g x = x → J x = x ∧ S x = x
  sq : ∀ x, J x = x → IsSquare x
  pre : CommPresemifield (galProduct J S β ω)
  skew : ∃ v : F, v ≠ 0 ∧ β*v = J β * J (S v)

section
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [CharP F p]
omit [Algebra k F] in
theorem bh_data (e ℓ d : ℕ) (hp : p ≠ 2) (he : 0 < e) (hd : admissible ℓ d)
    (hc : Nat.card F = ((p^e)^ℓ)^2) {β ω : F} (hβ : ¬ IsSquare β)
    (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω) :
    BHData (qAut F p e) (qAut F p e ^ ℓ) (qAut F p e ^ d) β ω (p^e) := by
  obtain ⟨hd0,hdlt,hg,hodd⟩ := hd
  have hq := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  have ho : Odd (p^e) := (Fact.out : p.Prime).odd_of_ne_two hp |>.pow
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp
  have hgb := qAut_order p he hc
  have hgp (x : F) : qAut F p e x = x^(p^e) := by
    simpa only [pow_one] using qAut_apply p e 1 x
  have hn := nonsquare_ne_zero hβ
  refine ⟨two_ne_zero p hp, hq, ho, hchar, ?_, hgp, hn, hω0, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hc, ← pow_mul (p^e) ℓ 2, Nat.mul_comm ℓ 2, pow_mul (p^e) 2 ℓ]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  · rwa [qAut_apply]
  · exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
  · exact pow_ne_one_of_lt_orderOf hd0.ne' (by omega)
  · intro h
    have heq : d = ℓ := pow_injOn_Iio_orderOf (x := qAut F p e)
      (show d < orderOf _ by omega) (show ℓ < orderOf _ by omega) h
    omega
  · rw [← pow_add, show ℓ+ℓ = orderOf (qAut F p e) by omega, pow_orderOf_eq_one]
  · intro x hx
    rw [qAut_apply, qAut_apply, ← pow_mul, ← pow_add] at hx
    rw [hgp]
    exact fixed_composite hq.le hg hodd hc hx
  · intro x hx
    rw [hgp] at hx
    simp only [qAut_apply]
    exact ⟨fixed_tower x _ hx ℓ, fixed_tower x _ hx d⟩
  · intro x hx
    rw [qAut_apply] at hx
    exact fixed_square ho.pow (Nat.one_le_pow _ _ hq.le) hc hchar hx
  · have eprod : galProduct (qAut F p e ^ ℓ) (qAut F p e ^ d) β ω =
        bh (p^e) ℓ d β ω := funext (fun x => funext (qAut_product p e ℓ d β ω x))
    rw [eprod]
    exact bh_presemifield p e ℓ d hp hg hodd hc β ω hβ hω0 hω
  · simp only [qAut_apply]
    exact exists_skew_coefficient hq hg hodd hc hn
end
end BH
