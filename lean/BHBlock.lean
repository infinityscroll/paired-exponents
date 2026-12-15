module
public import BHClassification

@[expose] public section

/-!
# Autotopisms preserve the real-coordinate lag

The two rows at i and Si would be independent if H(i,Si) were nonzero.
The column JS²i is forbidden at both rows. Applying the real and trace
constraints in succession kills the column JSi, an impossibility.
-/

noncomputable section
namespace BH
section
variable {G : Type*} [Group G]

lemma forbidden_two_steps {J S : G} (hJ : J*J = 1)
    (hS₂ : S*S ≠ 1) (hS₃ : S*S*S ≠ J) (hJS : J*S = S*J) (i : G) :
    ¬ allowed J S i (J*(S*(S*i))) := by
  intro h
  rcases h with h|h|h
  · have e := mul_left_cancel h
    rw [← mul_assoc] at e
    exact hS₂ (mul_right_cancel (e.trans (one_mul i).symm))
  · rw [← mul_assoc J, hJS, mul_assoc] at h
    have e := mul_left_cancel h
    rw [← mul_assoc] at e
    have he : J*S = 1 := mul_right_cancel (e.trans (one_mul i).symm)
    have hj : S = J := mul_left_cancel (he.trans hJ.symm)
    exact hS₂ (by rwa [hj])
  · rw [← mul_assoc S J, ← hJS, mul_assoc] at h
    have he : J*(S*S*S) = 1 := mul_right_cancel (by
      rw [mul_assoc, mul_assoc, mul_assoc]
      exact h.symm.trans (one_mul i).symm)
    exact hS₃ (mul_left_cancel (he.trans hJ.symm))

lemma cube_ne_bar {g : G} {ℓ d : ℕ} (ho : orderOf g = 2*ℓ) (hd : Odd (d+ℓ)) :
    g^d*g^d*g^d ≠ g^ℓ := by
  intro h
  rw [← pow_add, ← pow_add] at h
  have hh : g^(d+d+d+ℓ) = 1 := by
    rw [pow_add, h, ← pow_add, show ℓ+ℓ = orderOf g by omega, pow_orderOf_eq_one]
  have dv := orderOf_dvd_of_pow_eq_one hh
  rw [ho] at dv
  have dv2 := (show 2 ∣ 2*ℓ from dvd_mul_right _ _).trans dv
  obtain ⟨a, ha⟩ := hd
  omega
end

section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)

def minor (J : Γ) (M : E) (i u : Γ) : F :=
  mcoef M i * ccoef J M u - ccoef J M i * mcoef M u

lemma kill_column {J : Γ} {M N : E} {i u j : Γ}
    (det : minor J M i u ≠ 0) (ha : hentry J M N i j = 0) (hb : hentry J M N u j = 0) :
    mcoef N j = 0 ∧ ccoef J N j = 0 := by
  unfold hentry at ha hb
  rw [add_comm] at ha hb
  exact (two_by_two_solve det ha hb).symm

lemma kill_preceding {J S T : Γ} {β : F} {M N : E} {i u j : Γ}
    (r : EntryRules J S T β M N) (hβ : β ≠ 0) (det : minor J M i u ≠ 0)
    (hi : ¬ allowed J S i j) (hu : ¬ allowed J S u j) :
    mcoef N (T⁻¹*j) = 0 ∧ ccoef J N (T⁻¹*j) = 0 := by
  obtain ⟨h₁,v₁⟩ := r.forbidden hi
  obtain ⟨h₂,v₂⟩ := r.forbidden hu
  obtain ⟨hb,hd⟩ := kill_column det h₁ h₂
  simp only [ventry, hb, hd, mul_zero, add_zero] at v₁ v₂
  have factor (a b c : F) : a*(b*c) = b*(a*c) := by ring
  rw [factor β, factor (J β)] at v₁ v₂
  obtain ⟨hx,hy⟩ := two_by_two_solve det v₁ v₂
  exact ⟨(map_eq_zero_iff T T.injective).mp ((mul_eq_zero.mp hx).resolve_left hβ),
    (map_eq_zero_iff T T.injective).mp
      ((mul_eq_zero.mp hy).resolve_left ((map_ne_zero_iff J J.injective).mpr hβ))⟩

lemma autotopy_no_step {J S : Γ} {β : F} {M N : E}
    (r : EntryRules J S S β M N) (hβ : β ≠ 0)
    (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1) (hSS : S*S ≠ J)
    (hS₂ : S*S ≠ 1) (hS₃ : S*S*S ≠ J) (i : Γ) :
    hentry J M N i (S*i) = 0 := by
  by_contra h
  have ht : hentry J M N (S*i) i ≠ 0 := by rwa [r.symmetric]
  have det : minor J M i (S*i) ≠ 0 :=
    two_by_two h ht (r.forbidden (off_diagonal hJ hS i)).1
  have hi := forbidden_two_steps hJJ hS₂ hS₃ (gal_comm J S) i
  have hu := cross_forbidden hJJ hJ hS hSS
    (show allowed J S (S*i) (S*(S*i)) from Or.inr (Or.inl rfl))
  obtain ⟨hb,hf⟩ := kill_preceding r hβ det hi hu
  have he : S⁻¹*(J*(S*(S*i))) = J*(S*i) := by
    rw [← mul_assoc J S, gal_comm J S, mul_assoc, inv_mul_cancel_left]
  rw [he, mcoef_shift hJJ, map_eq_zero_iff J J.injective] at hb
  rw [he, ccoef_shift, map_eq_zero_iff J J.injective] at hf
  apply h
  rw [hentry, hf, hb, mul_zero, mul_zero, add_zero]

/-- Every nonzero real entry of an autotopism has the conjugation lag. -/
lemma autotopy_block {J S : Γ} {β : F} {M N : E}
    (r : EntryRules J S S β M N) (hβ : β ≠ 0)
    (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1) (hSS : S*S ≠ J)
    (hS₂ : S*S ≠ 1) (hS₃ : S*S*S ≠ J) :
    ∀ i j : Γ, j ≠ J*i → hentry J M N i j = 0 := by
  intro i j hne
  have hz := autotopy_no_step r hβ hJJ hJ hS hSS hS₂ hS₃
  by_cases h : allowed J S i j
  · rcases h with h|h|h
    · exact (hne h).elim
    · rw [h, hz]
    · rw [r.symmetric, h, hz]
  · exact (r.forbidden h).1
end
end BH
