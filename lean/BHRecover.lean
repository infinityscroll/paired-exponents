module
public import BHEntries

@[expose] public section

/-!
# Recovery from the two projection matrices

If H(i,j) is nonzero, H(Ji,Jj) is its conjugate and H(i,Jj) must vanish.
Hence the rows indexed i and Ji of the two-column matrix [M,JM] are independent.
Applying the two support constraints in succession forces T to lie in the set of
allowed lags or its J translate.
-/

noncomputable section
namespace BH

section Group
variable {G : Type*} [Group G] {J S T i j : G}

lemma cross_forbidden (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1)
    (hSS : S*S ≠ J) (h : allowed J S i j) : ¬ allowed J S i (J*j) := by
  have fix {g x : G} (he : g*x = x) : g = 1 :=
    mul_right_cancel (he.trans (one_mul x).symm)
  intro h'
  rcases h with h | h | h
  · subst j
    rw [← mul_assoc, hJJ, one_mul] at h'
    rcases h' with hh | hh | hh
    · exact hJ (fix hh.symm)
    · exact hS (fix hh.symm)
    · exact hS (fix hh.symm)
  · subst j
    rcases h' with hh | hh | hh
    · exact hS (fix (mul_left_cancel hh))
    · exact hJ (fix hh)
    · have e : S * (J*S) = 1 := fix (by rw [mul_assoc, mul_assoc]; exact hh.symm)
      have es : J*S = S⁻¹ := (eq_inv_of_mul_eq_one_right e)
      have es' : J*(S*S) = 1 := by rw [← mul_assoc, es, inv_mul_cancel]
      exact hSS (mul_left_cancel (es'.trans hJJ.symm))
  · subst i
    rcases h' with hh | hh | hh
    · exact hS (fix (mul_left_cancel hh).symm)
    · rw [← mul_assoc] at hh
      exact hSS (mul_right_cancel hh.symm)
    · exact hJ (fix (mul_left_cancel hh).symm)

/-- All six possibilities before imposing numerical bounds on d and d'. -/
def candidate (J S T : G) : Prop :=
  T = J ∨ T = S ∨ S*T = 1 ∨ T = 1 ∨ T = S*J ∨ S*T = J

lemma candidate_of_allowed (hJJ : J*J = 1)
    (h : allowed J S i (T*i) ∨ allowed J S (J*i) (T*i)) : candidate J S T := by
  unfold candidate
  rcases h with (h|h|h) | (h|h|h)
  · exact Or.inl (mul_right_cancel h)
  · exact Or.inr (Or.inl (mul_right_cancel h))
  · rw [← mul_assoc] at h
    exact Or.inr (Or.inr (Or.inl (mul_right_cancel (h.symm.trans (one_mul i).symm))))
  · rw [← mul_assoc, hJJ] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl (mul_right_cancel h))))
  · rw [← mul_assoc] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mul_right_cancel h)))))
  · rw [← mul_assoc] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mul_right_cancel h.symm)))))
end Group

section Algebra
variable {F : Type*} [Field F]

lemma two_by_two {a c u w b d v z : F}
    (h₁ : c*b + a*d ≠ 0) (h₂ : w*v + u*z ≠ 0) (h₃ : c*v + a*z = 0) :
    a*w - c*u ≠ 0 := by
  intro he
  apply mul_ne_zero h₁ h₂
  calc
    (c*b + a*d)*(w*v + u*z) =
      (a*w-c*u)*(d*v-b*z) + (c*v+a*z)*(w*b+u*d) := by ring
    _ = 0 := by rw [he, h₃]; ring

lemma two_by_two_solve {a c u w x y : F} (h : a*w - c*u ≠ 0)
    (hx : a*x + c*y = 0) (hy : u*x + w*y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*w - c*u) * x = 0 from ?_)).resolve_left h
    calc
      _ = w*(a*x + c*y) - c*(u*x + w*y) := by ring
      _ = 0 := by rw [hx, hy]; ring
  · apply (mul_eq_zero.mp (show (a*w - c*u) * y = 0 from ?_)).resolve_left h
    calc
      _ = a*(u*x + w*y) - u*(a*x + c*y) := by ring
      _ = 0 := by rw [hx, hy]; ring
end Algebra

section Entries
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)
variable {J S T : F ≃ₐ[k] F} {β : F} {M N : F ≃ₗ[k] F}

lemma entry_recover (r : EntryRules (k := k) J S T β M N) (h2 : (2:F) ≠ 0)
    (hβ : β ≠ 0) (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1) (hSS : S*S ≠ J) :
    candidate J S T := by
  obtain ⟨i, j, hij⟩ := hentry_exists J h2 M N
  have ok : allowed J S i j := by_contra (fun h => hij (r.forbidden h).1)
  have hij' : hentry J M N (J*i) (J*j) ≠ 0 := by
    rw [hentry_shift hJJ]
    exact (map_ne_zero_iff J J.injective).mpr hij
  have cross := (r.forbidden (cross_forbidden hJJ hJ hS hSS ok)).1
  have det := two_by_two hij hij' cross
  apply candidate_of_allowed (i := i) hJJ
  by_contra! h
  obtain ⟨h₁,v₁⟩ := r.forbidden h.1
  obtain ⟨h₂,v₂⟩ := r.forbidden h.2
  unfold hentry at h₁ h₂
  rw [add_comm] at h₁ h₂
  obtain ⟨hd,hb⟩ := two_by_two_solve det h₁ h₂
  simp only [ventry, hb, hd, inv_mul_cancel_left, mul_zero, add_zero] at v₁ v₂
  have factor (a b c : F) : a*(b*c) = b*(a*c) := by ring
  rw [factor β, factor (J β)] at v₁ v₂
  obtain ⟨hu,hw⟩ := two_by_two_solve det v₁ v₂
  have eb : mcoef N i = 0 := (map_eq_zero_iff T T.injective).mp
    ((mul_eq_zero.mp hu).resolve_left hβ)
  have ed : ccoef J N i = 0 := (map_eq_zero_iff T T.injective).mp
    ((mul_eq_zero.mp hw).resolve_left ((map_ne_zero_iff J J.injective).mpr hβ))
  apply hij
  rw [r.symmetric, hentry, eb, ed, mul_zero, mul_zero, add_zero]

end Entries
end BH
