module
public import BHBlock

@[expose] public section

/-! A local normal form for the two input columns, sufficient to control the norm. -/
noncomputable section
namespace BH
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)

lemma trace_symmetric {J S T : Γ} (hJJ : J*J = 1)
    {β ω β' ω' : F} (h2 : (2:F) ≠ 0) (hw : J ω' = -ω') (hw0 : ω' ≠ 0)
    {M N L : E}
    (h : ∀ x y, L (galProduct J S β ω x y) = galProduct J T β' ω' (M x) (N y)) :
    ∀ i j, ventry J T β' M N i j = ventry J T β' M N j i := by
  obtain ⟨_, g, _, hg⟩ := isotopy_projections hJJ h2 hw hw0 h
  intro i j
  have hsym (x y : F) : tracePart J T β' (M x) (N y) = tracePart J T β' (N x) (M y) := by
    rw [hg, product_swap, ← hg]
    simp only [tracePart, map_add, map_mul]
    ring
  rw [← read_trace, show (fun x y => tracePart J T β' (M x) (N y)) =
    (fun x y => tracePart J T β' (N x) (M y)) from funext (fun x => funext (hsym x)), read_trace]
  unfold ventry
  ring

lemma regular_block {J S : Γ} {β : F} {M N : E}
    (r : EntryRules J S S β M N) (h2 : (2:F) ≠ 0)
    (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1)
    (hz : ∀ i j : Γ, j ≠ J*i → hentry J M N i j = 0) :
    ∃ i : Γ, mcoef M i ≠ 0 ∧ hentry J M N i (J*i) ≠ 0 ∧ minor J M i (J*i) ≠ 0 := by
  obtain ⟨i,j,h⟩ := hentry_exists J h2 M N
  have he : j = J*i := by_contra (fun hn => h (hz i j hn))
  subst j
  have det (u : Γ) (hu : hentry J M N u (J*u) ≠ 0) : minor J M u (J*u) ≠ 0 :=
    two_by_two hu (by rwa [r.symmetric] : hentry J M N (J*u) u ≠ 0)
      (r.forbidden (off_diagonal hJ hS u)).1
  by_cases hi : mcoef M i = 0
  · have hc : ccoef J M i ≠ 0 := by
      intro hc
      exact h (by simp [hentry, hi, hc])
    have hn : hentry J M N (J*i) (J*(J*i)) ≠ 0 := by
      rw [← mul_assoc, hJJ, one_mul, r.symmetric]
      exact h
    exact ⟨J*i, by rw [mcoef_shift hJJ]; exact (map_ne_zero_iff J J.injective).mpr hc,
      hn, det _ hn⟩
  · exact ⟨i, hi, h, det _ h⟩

lemma column_ratio {J S : Γ} {β : F} {M N : E}
    (r : EntryRules J S S β M N) (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1)
    {i : Γ} (ha : mcoef M i ≠ 0) (h : hentry J M N i (J*i) ≠ 0)
    (det : minor J M i (J*i) ≠ 0) :
    ∃ u : F, u ≠ 0 ∧ J u = u ∧ mcoef N i = u*mcoef M i ∧ ccoef J N i = -(u*ccoef J M i) := by
  let u := mcoef N i / mcoef M i
  have hb : mcoef N i = u*mcoef M i := (div_mul_cancel₀ _ ha).symm
  have hf : ccoef J N i = -(u*ccoef J M i) := by
    have hh := (r.forbidden (off_diagonal hJ hS i)).1
    rw [hentry, hb] at hh
    apply mul_left_cancel₀ ha
    linear_combination hh
  have hu : u ≠ 0 := by
    intro he
    apply h
    rw [r.symmetric, hentry, hb, hf, he]
    ring
  have hju : J u = u := by
    have hh := r.symmetric i (J*i)
    simp only [hentry, mcoef_shift hJJ, ccoef_shift, hf, hb, map_mul, map_neg] at hh
    apply mul_right_cancel₀ det
    unfold minor
    rw [mcoef_shift hJJ, ccoef_shift]
    linear_combination hh
  exact ⟨u,hu,hju,hb,hf⟩

omit [Finite F] in
lemma factor_ne_zero {J S : Γ} {β a c : F} (hβ : β ≠ 0) (ha : a ≠ 0)
    (h : a * J a - c * J c ≠ 0)
    (hcross : -β*a*S (J c) + J β*c*S (J a) = 0) :
    β*a*S a - J β*c*S c ≠ 0 := by
  intro he
  have hd := (map_ne_zero_iff S S.injective).mpr h
  rw [map_sub, map_mul, map_mul] at hd
  apply mul_ne_zero (mul_ne_zero hβ ha) hd
  linear_combination S (J a) * he + S c * hcross

lemma ratio_fixed {J S : Γ} {β : F} {M N : E}
    (r : EntryRules J S S β M N) (hJJ : J*J = 1) (hJ : J ≠ 1) (hS : S ≠ 1)
    (hSS : S*S ≠ J) (hsj : S ≠ J) (hβ : β ≠ 0)
    (hz : ∀ i j : Γ, j ≠ J*i → hentry J M N i j = 0)
    (hsym : ∀ i j, ventry J S β M N i j = ventry J S β M N j i)
    {i : Γ} (ha : mcoef M i ≠ 0) (det : minor J M i (J*i) ≠ 0)
    {u : F} (hu : u ≠ 0) (hju : J u = u)
    (hb : mcoef N i = u*mcoef M i) (hf : ccoef J N i = -(u*ccoef J M i)) :
    S u = u := by
  have zero (j : Γ) (h₁ : j ≠ i) (h₂ : j ≠ J*i) : mcoef N j = 0 ∧ ccoef J N j = 0 :=
    kill_column det (hz i j h₂) (hz (J*i) j (by rwa [← mul_assoc, hJJ, one_mul]))
  have fix {g x : Γ} (he : g*x = x) : g = 1 :=
    mul_right_cancel (he.trans (one_mul x).symm)
  obtain ⟨hb₁,hf₁⟩ := zero (S*i) (fun h => hS (fix h)) (fun h => hsj (mul_right_cancel h))
  obtain ⟨hb₂,hf₂⟩ := zero (S⁻¹*i) (fun h => hS (inv_eq_one.mp (fix h))) (by
    intro h
    have he : S⁻¹ = J := mul_right_cancel h
    apply hsj
    apply mul_left_cancel (a := J)
    rw [hJJ, ← he, inv_mul_cancel])
  have hb₃ : mcoef N (J*(S*i)) = 0 := by rw [mcoef_shift hJJ, hf₁, map_zero]
  have hf₃ : ccoef J N (J*(S*i)) = 0 := by rw [ccoef_shift, hb₁, map_zero]
  have hc := (r.forbidden (cross_forbidden hJJ hJ hS hSS
    (show allowed J S i (S*i) from Or.inr (Or.inl rfl)))).2
  have hsji : S⁻¹*(J*(S*i)) = J*i := by
    rw [← mul_assoc J S, gal_comm J S, mul_assoc, inv_mul_cancel_left]
  simp only [ventry, hb₃, hf₃, hsji, mcoef_shift hJJ, ccoef_shift, hb, hf, map_neg,
    map_mul, hju, mul_zero, add_zero] at hc
  have hx : -β * mcoef M i * S (J (ccoef J M i)) +
      J β * ccoef J M i * S (J (mcoef M i)) = 0 := by
    apply mul_left_cancel₀ ((map_ne_zero_iff S S.injective).mpr hu)
    rw [mul_zero]
    linear_combination hc
  have hn := factor_ne_zero hβ ha (J := J) (S := S) (c := ccoef J M i)
    (by unfold minor at det; rwa [mcoef_shift hJJ, ccoef_shift] at det) hx
  have he := hsym i (S*i)
  simp only [ventry, hb₁, hf₁, hb₂, hf₂, inv_mul_cancel_left, hf, hb,
    map_zero, map_neg, map_mul, mul_zero, add_zero, zero_add] at he
  apply mul_right_cancel₀ hn
  linear_combination he
end BH
