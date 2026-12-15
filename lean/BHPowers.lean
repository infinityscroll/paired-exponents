module
public import BHTrace

@[expose] public section

/-! Elementary finite field facts used by the BH complement construction. -/

noncomputable section
namespace BH

variable {F : Type*} [Field F]

/-- An element whose n-th power is -1, obtained from a generator of the unit group. -/
theorem exists_neg_power [Finite F] (n : ℕ) (h : 2*n ∣ Nat.card F - 1) :
    ∃ z : F, z ≠ 0 ∧ z^n = -1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units] at hg
  obtain ⟨j, hj⟩ := h
  have ho : orderOf g = 2 * (j*n) := by rw [hg, hj]; ring
  have hp := orderOf_pos g
  have hn : (g^j)^n ≠ 1 := by
    rw [← pow_mul]
    exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
  have hs : ((g^j)^n)^2 = 1 := by
    rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, show j*n*2 = orderOf g by omega, pow_orderOf_eq_one]
  refine ⟨↑(g^j), Units.ne_zero _, ?_⟩
  have hs' : ((↑(g^j) : F)^n)^2 = 1 := by
    simpa using congrArg Units.val hs
  have hn' : (↑(g^j) : F)^n ≠ 1 := by
    intro e
    exact hn (Units.val_injective (by simpa using e))
  exact (sq_eq_one_iff.mp hs').resolve_left hn'

lemma sq_sub_one_nat {q : ℕ} (hq : Odd q) : q^2 - 1 = (q-1)*(q+1) := by
  obtain ⟨a, rfl⟩ := hq
  rw [Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

lemma dvd_even_minus {q : ℕ} (hq : Odd q) : 2 * (q - 1) ∣ q^2 - 1 := by
  rw [sq_sub_one_nat hq]
  obtain ⟨a, rfl⟩ := hq
  exact ⟨a+1, by rw [Nat.add_sub_cancel]; ring⟩

lemma dvd_even_plus {q : ℕ} (hq : Odd q) : 2 * (q + 1) ∣ q^2 - 1 := by
  rw [sq_sub_one_nat hq]
  obtain ⟨a, rfl⟩ := hq
  exact ⟨a, by rw [Nat.add_sub_cancel]; ring⟩

lemma fixed_tower (x : F) (n : ℕ) (h : x^n = x) (a : ℕ) : x^(n^a) = x := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, ih, h]

lemma fixed_even {q i : ℕ} (x : F) (h : x^(q^2) = x) (hi : Even i) : x^(q^i) = x := by
  obtain ⟨a, rfl⟩ := hi
  rw [← two_mul, pow_mul]
  exact fixed_tower x (q^2) h a

lemma fixed_odd {q i : ℕ} (x : F) (h : x^(q^2) = x) (hi : Odd i) : x^(q^i) = x^q := by
  obtain ⟨a, rfl⟩ := hi
  rw [pow_succ, pow_mul, fixed_even x h (even_two_mul a)]

/-- ξ and k can be chosen inside the fixed field of x ↦ x^(q^2). -/
theorem finite_scalars [Finite F] {q ℓ u : ℕ} (hq : Odd q) (hq1 : 1 < q)
    (hl : Even ℓ) (hu : Odd u) (hc : Nat.card F = (q^ℓ)^2) :
    ∃ k ξ : F, k^(q^ℓ) = k ∧ ξ^(q^ℓ) = ξ ∧ k^(q^u) * k = -1 ∧
      ξ^(q^u) = -ξ ∧ ξ ≠ 0 := by
  have hd : q^2 - 1 ∣ Nat.card F - 1 := by
    rw [hc, ← pow_mul, Nat.mul_comm ℓ 2, pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one (q^2) ℓ
  obtain ⟨k, hk0, hk⟩ := exists_neg_power (F := F) (q+1) ((dvd_even_plus hq).trans hd)
  obtain ⟨ξ, hξ0, hξ⟩ := exists_neg_power (F := F) (q-1) ((dvd_even_minus hq).trans hd)
  rw [pow_succ] at hk
  have hξ' : ξ^q = -ξ := by
    calc
      ξ^q = ξ^(q-1) * ξ := by rw [← pow_succ, Nat.sub_add_cancel hq1.le]
      _ = -ξ := by rw [hξ]; ring
  have hk2 : k^(q^2) = k := by
    apply mul_right_cancel₀ (pow_ne_zero q hk0)
    rw [sq q, pow_mul, ← mul_pow, hk, hq.neg_one_pow, mul_comm k, hk]
  have hξ2 : ξ^(q^2) = ξ := by rw [sq q, pow_mul, hξ', hq.neg_pow, hξ', neg_neg]
  exact ⟨k, ξ, fixed_even k hk2 hl, fixed_even ξ hξ2 hl,
    by rw [fixed_odd k hk2 hu, hk], by rw [fixed_odd ξ hξ2 hu, hξ'], hξ0⟩

lemma even_exponent_half_odd {q ℓ : ℕ} (hq : Odd q) (hl : Even ℓ) :
    ∃ u : ℕ, q^ℓ + 1 = 2*(2*u+1) := by
  obtain ⟨a, rfl⟩ := hl
  obtain ⟨b, hb⟩ := hq.pow (n := a)
  exact ⟨b*b+b, by rw [pow_add, hb]; ring⟩

/-- Trace-zero elements in the quadratic extension are nonsquares for even ℓ. -/
theorem trace_zero_nonsquare [Finite F] {q ℓ : ℕ} (h2 : (2 : F) ≠ 0)
    (hq : Odd q) (hq1 : 1 < q) (hl : Even ℓ) (hc : Nat.card F = (q^ℓ)^2)
    {ω : F} (h0 : ω ≠ 0) (hω : ω^(q^ℓ) = -ω) : ¬ IsSquare ω := by
  have hQ : 1 ≤ q^ℓ := Nat.one_le_pow ℓ q (by omega)
  have hp : ω^(q^ℓ-1) = -1 := by
    apply mul_right_cancel₀ h0
    rw [← pow_succ, Nat.sub_add_cancel hQ, hω]
    ring
  obtain ⟨u, hu⟩ := even_exponent_half_odd hq hl
  have hn : ω^((q^ℓ-1)*(2*u+1)) = -1 := by
    rw [pow_mul, hp, (show Odd (2*u+1) from ⟨u, rfl⟩).neg_one_pow]
  have he : 2*((q^ℓ-1)*(2*u+1)) = (q^ℓ)^2 - 1 := by
    rw [sq_sub_one_nat hq.pow, hu]
    ring
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro h
    simp [hz, h] at h0
  let _ := Fintype.ofFinite F
  have h1 := FiniteField.pow_card_sub_one_eq_one z hz0
  rw [← Nat.card_eq_fintype_card, hc] at h1
  rw [hz, ← sq, ← pow_mul, he, h1] at hn
  exact h2 (by linear_combination hn)

theorem trace_zero_exists [Finite F] {Q : ℕ} (hQ : Odd Q) (hQ1 : 1 ≤ Q)
    (hc : Nat.card F = Q^2) : ∃ ω : F, ω ≠ 0 ∧ ω^Q = -ω := by
  obtain ⟨ω, h0, hp⟩ := exists_neg_power (F := F) (Q-1) (by rw [hc]; exact dvd_even_minus hQ)
  refine ⟨ω, h0, ?_⟩
  calc
    ω^Q = ω^(Q-1)*ω := by rw [← pow_succ, Nat.sub_add_cancel hQ1]
    _ = -ω := by rw [hp]; ring

#print axioms finite_scalars
#print axioms trace_zero_nonsquare
#print axioms trace_zero_exists
end BH
