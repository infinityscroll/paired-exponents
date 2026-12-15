module
public import BHStrong

@[expose] public section

/-! Arithmetic of q-Frobenius exponents, valid for every cyclic subgroup. -/
noncomputable section
namespace BH
section
variable {G : Type*} [Group G]

structure LagFacts (J S T : G) (ℓ d d' : ℕ) : Prop where
  jj : J*J = 1
  j : J ≠ 1
  s : S ≠ 1
  t : T ≠ 1
  ss : S*S ≠ J
  tt : T*T ≠ 1
  reduce : candidate J S T → d = d' ∨ d+d' = ℓ
  st : d+d' = ℓ → S*T = J
  bad : d ≠ d' → ∀ i : G, ¬ allowed J S i (T*i)
  ttt : d+d' = ℓ → T*T*T ≠ 1

lemma lag_facts {g : G} {ℓ d d' : ℕ} (ho : orderOf g = 2*ℓ)
    (hℓ : 2 < ℓ) (hd : admissible ℓ d) (hd' : admissible ℓ d') :
    LagFacts (g^ℓ) (g^d) (g^d') ℓ d d' := by
  obtain ⟨hd0, hdlt, hcop, hodd⟩ := hd
  obtain ⟨hd'0, hd'lt, _, _⟩ := hd'
  have inj {i j : ℕ} (hi : i < 2*ℓ) (hj : j < 2*ℓ) (h : g^i = g^j) : i = j :=
    pow_injOn_Iio_orderOf (x := g) (show i < orderOf g by omega)
      (show j < orderOf g by omega) h
  have nz {i : ℕ} (hi : 0 < i) (hj : i < 2*ℓ) : g^i ≠ 1 := by
    intro h
    have hv := inj hj (j := 0) (by omega) (h.trans (pow_zero _).symm)
    omega
  have ntj : g^d' ≠ g^ℓ := by
    intro h
    have hv := inj (i := d') (j := ℓ) (by omega) (by omega) h
    omega
  have nts : g^d * g^d' ≠ 1 := by rw [← pow_add]; exact nz (by omega) (by omega)
  have nt := nz hd'0 (by omega)
  refine ⟨?_, nz (by omega) (by omega), nz hd0 (by omega), nt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_add, show ℓ+ℓ = orderOf g by omega, pow_orderOf_eq_one]
  · rw [← pow_add]
    intro h
    have hv := inj (i := d+d) (j := ℓ) (by omega) (by omega) h
    have h1 := hcop.eq_one_of_dvd (show d ∣ ℓ from ⟨2, by omega⟩)
    omega
  · rw [← pow_add]; exact nz (by omega) (by omega)
  · rintro (h|h|h|h|h|h)
    · exact (ntj h).elim
    · exact Or.inl (inj (by omega) (by omega) h.symm)
    · exact (nts h).elim
    · exact (nt h).elim
    · rw [← pow_add] at h
      have hv := inj (i := d') (j := d+ℓ) (by omega) (by omega) h
      omega
    · rw [← pow_add] at h
      exact Or.inr (inj (by omega) (by omega) h)
  · intro h
    rw [← pow_add, h]
  · rintro hne i (h|h|h)
    · exact ntj (mul_right_cancel h)
    · exact hne (inj (by omega) (by omega) (mul_right_cancel h.symm))
    · rw [← mul_assoc] at h
      exact nts (mul_right_cancel (h.symm.trans (one_mul i).symm))
  · intro hsum h
    rw [← pow_add, ← pow_add] at h
    have dv := orderOf_dvd_of_pow_eq_one h
    rw [ho] at dv
    have dv2 := (show 2 ∣ 2*ℓ from dvd_mul_right _ _).trans dv
    obtain ⟨a, ha⟩ := hodd
    omega
end

section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)

/-- The lag of any isotopy, and the stricter conclusion in the strong case. -/
lemma lag_recovery {J S T : Γ} {β : F} {M N : E} {ℓ d d' : ℕ}
    (facts : LagFacts J S T ℓ d d') (r : EntryRules J S T β M N)
    (h2 : (2:F) ≠ 0) (hβ : β ≠ 0) :
    (d = d' ∨ d+d' = ℓ) ∧ (M = N → d = d') := by
  have ha := facts.reduce (entry_recover r h2 hβ facts.jj facts.j facts.s facts.ss)
  refine ⟨ha, ?_⟩
  intro e
  subst N
  by_contra hne
  have hs := ha.resolve_left hne
  exact strong_obstruction r h2 hβ facts.jj facts.j facts.s facts.t facts.tt
    (facts.ttt hs) (facts.st hs) (facts.bad hne)
end
end BH
