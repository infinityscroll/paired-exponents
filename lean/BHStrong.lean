module
public import BHRecover

@[expose] public section

/-!
# Strong isotopy

For strong isotopy the diagonal of H forces disjoint supports of M and JM.
If the lag T is forbidden, any nonzero M coefficient forces nonzero M
coefficients at both of its T-neighbours.  When ST = J the H entry joining
these neighbours after conjugation has a forbidden lag.
-/
noncomputable section
namespace BH
section
variable {G : Type*} [Group G] {J S T : G}

lemma off_diagonal (hJ : J ≠ 1) (hS : S ≠ 1) (i : G) : ¬ allowed J S i i := by
  intro h
  rcases h with h|h|h
  · exact hJ (mul_right_cancel (h.symm.trans (one_mul i).symm))
  · exact hS (mul_right_cancel (h.symm.trans (one_mul i).symm))
  · exact hS (mul_right_cancel (h.symm.trans (one_mul i).symm))

lemma complementary_obstruction (hST : S*T = J) (hJS : J*S = S*J)
    (hJJ : J*J = 1) (hT : T ≠ 1) (hT₂ : T*T ≠ 1) (hT₃ : T*T*T ≠ 1)
    (i : G) : ¬ allowed J S (T⁻¹*i) (J*(T*i)) := by
  intro h
  rcases h with h|h|h
  · have hv := mul_right_cancel (mul_left_cancel h)
    apply hT₂
    calc
      _ = T * T⁻¹ := congrArg (T * ·) hv
      _ = 1 := mul_inv_cancel _
  · have h' : J*T = S*T⁻¹ := mul_right_cancel (by rw [mul_assoc, mul_assoc]; exact h)
    apply hT₃
    apply mul_left_cancel (a := S)
    calc
      _ = J*T*T := by rw [← mul_assoc, ← mul_assoc, hST]
      _ = S := by rw [h', mul_assoc, inv_mul_cancel, mul_one]
      _ = S*1 := (mul_one _).symm
  · have h' : T⁻¹ = S*(J*T) := mul_right_cancel (by rw [mul_assoc, mul_assoc]; exact h)
    rw [← mul_assoc, ← hJS, mul_assoc, hST, hJJ] at h'
    exact hT (inv_eq_one.mp h')
end

section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)

lemma mcoef_exists (M : E) : ∃ i : Γ, mcoef M i ≠ 0 := by
  by_contra! h
  have e : M (M.symm 1) = ∑ i : Γ, mcoef M i * i (M.symm 1) :=
    expand_map M.toLinearMap (M.symm 1)
  simp [h] at e

lemma strong_obstruction {J S T : Γ} {β : F} {M : E}
    (r : EntryRules J S T β M M) (h2 : (2:F) ≠ 0)
    (hβ : β ≠ 0) (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1)
    (hT : T ≠ 1) (hT₂ : T*T ≠ 1) (hT₃ : T*T*T ≠ 1)
    (hST : S*T = J) (hbad : ∀ i : Γ, ¬ allowed J S i (T*i)) : False := by
  have hd (i : Γ) (hi : mcoef M i ≠ 0) : ccoef J M i = 0 := by
    have h := (r.forbidden (off_diagonal hJ hS i)).1
    rw [hentry, mul_comm (ccoef J M i), ← two_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)).resolve_left hi
  obtain ⟨i, hi⟩ := mcoef_exists M
  obtain ⟨h,v⟩ := r.forbidden (hbad i)
  rw [hentry, hd i hi, zero_mul, zero_add] at h
  have ct := (mul_eq_zero.mp h).resolve_left hi
  simp only [ventry, hd i hi, ct, inv_mul_cancel_left, zero_mul, mul_zero, add_zero] at v
  have vn := (mul_eq_zero.mp v).resolve_left hβ
  have nz : T (mcoef M (T⁻¹*i)) * mcoef M (T*i) ≠ 0 := by
    intro e
    rw [e, add_zero] at vn
    exact mul_ne_zero hi ((map_ne_zero_iff T T.injective).mpr hi) vn
  have hz := (r.forbidden
    (complementary_obstruction hST (gal_comm J S) hJJ hT hT₂ hT₃ i)).1
  have hl : mcoef M (T⁻¹*i) ≠ 0 :=
    (map_ne_zero_iff T T.injective).mp (left_ne_zero_of_mul nz)
  rw [hentry, hd _ hl, zero_mul, zero_add, ccoef_shift] at hz
  exact mul_ne_zero hl ((map_ne_zero_iff J J.injective).mpr (right_ne_zero_of_mul nz)) hz

end
end BH
