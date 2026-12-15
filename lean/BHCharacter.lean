module
public import BHAction

@[expose] public section

/-! Elementary quadratic character on the field fixed by g². -/
noncomputable section
namespace BH
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {g J S : F ≃ₐ[k] F} {β ω : F} {q : ℕ}

def chiExp (q : ℕ) := (q+1)*((q-1)/2)

lemma chiExp_double (h : Odd q) : 2 * chiExp q = q^2 - 1 := by
  rw [sq_sub_one_nat h, chiExp, mul_left_comm, show 2*((q-1)/2) = q-1 by
    obtain ⟨a,ha⟩ := h; omega, mul_comm]

lemma quad_power_iff (D : BHData g J S β ω q) (z : F) : quad g z ↔ z^(q^2) = z := by
  rw [quad, D.gpow, D.gpow, sq q, pow_mul]

lemma quad_of_power (D : BHData g J S β ω q) {z : F} (h : z^(q^2-1) = 1) : quad g z := by
  apply (quad_power_iff D _).mpr
  have hq := Nat.one_le_pow 2 q D.q1.le
  calc
    _ = z^(q^2-1)*z := by rw [← pow_succ, Nat.sub_add_cancel hq]
    _ = z := by rw [h, one_mul]

lemma quadratic_character (D : BHData g J S β ω q) {z : F} (hz : quad g z) (hn : z ≠ 0) :
    z^chiExp q = 1 ∨ z^chiExp q = -1 := by
  apply sq_eq_one_iff.mp
  rw [← pow_mul, Nat.mul_comm, chiExp_double D.odd]
  exact fixed_power (Nat.one_le_pow 2 q D.q1.le) hn ((quad_power_iff D z).mp hz)

lemma norm_square_character (D : BHData g J S β ω q) {z u : F}
    (hu : u ≠ 0) (hgu : g u = u) (hn : z*g z = u^2) :
    z^chiExp q = 1 := by
  rw [D.gpow] at hn hgu
  rw [chiExp, pow_mul, pow_succ, mul_comm (z^q), hn, ← pow_mul,
    show 2*((q-1)/2) = q-1 by obtain ⟨a,ha⟩ := D.odd; omega]
  exact fixed_power D.q1.le hu hgu

lemma minus_ne_plus (h : (2:F) ≠ 0) : (-1:F) ≠ 1 := by
  intro he
  apply h
  linear_combination -he

variable [Finite F]

lemma quadratic_nonsquare (D : BHData g J S β ω q) :
    ∃ z : F, quad g z ∧ z ≠ 0 ∧ z^chiExp q = -1 := by
  obtain ⟨z,hz,h⟩ := exists_neg_power (F := F) (chiExp q) (by rw [chiExp_double D.odd]; exact D.dvd)
  refine ⟨z, quad_of_power D ?_, hz,h⟩
  rw [← chiExp_double D.odd, Nat.mul_comm, pow_mul, h]
  ring

lemma quadratic_square_root (D : BHData g J S β ω q) {z : F} (hn : z ≠ 0)
    (hc : z^chiExp q = 1) : ∃ w : F, quad g w ∧ w ≠ 0 ∧ z = w^2 := by
  let _ := Fintype.ofFinite F
  obtain ⟨a,ha⟩ := D.dvd
  have hdiv : Fintype.card F / 2 = chiExp q * a := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two D.char),
      ← Nat.card_eq_fintype_card, ha, ← Nat.mul_assoc, chiExp_double D.odd]
  have hs : IsSquare z := (FiniteField.isSquare_iff D.char hn).mpr
    (by rw [hdiv, pow_mul, hc, one_pow])
  obtain ⟨w,hw⟩ := hs.exists_sq
  refine ⟨w, quad_of_power D ?_, ?_, hw⟩
  · rw [← chiExp_double D.odd, pow_mul, ← hw, hc]
  · intro he
    exact hn (by rw [hw, he]; ring)

lemma square_or_translate (D : BHData g J S β ω q) {u z : F}
    (hu : u ≠ 0) (hc : u^chiExp q = -1) (hz : quad g z) (hn : z ≠ 0) :
    (∃ w : F, quad g w ∧ w ≠ 0 ∧ z = w^2) ∨
    (∃ w : F, quad g w ∧ w ≠ 0 ∧ z = u*w^2) := by
  rcases quadratic_character D hz hn with h|h
  · exact Or.inl (quadratic_square_root D hn h)
  · have e : (z/u)^chiExp q = 1 := by
      rw [div_pow, hc, h, div_self (neg_ne_zero.mpr one_ne_zero)]
    obtain ⟨w,hw,hw0,he⟩ := quadratic_square_root D (div_ne_zero hn hu) e
    exact Or.inr ⟨w,hw,hw0,by rw [← he, mul_div_cancel₀ _ hu]⟩
end BH
