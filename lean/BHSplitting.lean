module
public import BHClasses

@[expose] public section

/-! Two commutative strong classes for every admissible BH product with ℓ > 2. -/
noncomputable section
namespace BH
variable {F : Type*} [Field F] [Finite F]

section
variable {k : Type*} [Field k] [Algebra k F]
variable {g J S : F ≃ₐ[k] F} {β ω v ζ : F} {q : ℕ}
local notation "P" => galProduct J S β ω
local notation "C" => act g J v ζ
local notation "E" => (F ≃ₗ[k] F)
local notation "Op" => (F → F → F)

lemma square_carries (A : AdjModel g J S β ω q v ζ) {z w : F}
    (hz : quad g z) (hw : quad g w) (hn : w ≠ 0) :
    StrongBy k (twist P (C (z*w^2))) (twist P (C z)) := by
  refine ⟨actEquiv A hw hn,.refl k F,?_⟩
  intro x y
  change P (C (z*w^2) x) y = P (C z (C w x)) (C w y)
  rw [← act_selfadj A hw, act_mul A hw, act_mul A (quad_mul hz hw)]
  rw [show w*(z*w) = z*w^2 by ring]

lemma square_is_strong (A : AdjModel g J S β ω q v ζ) {w : F}
    (hw : quad g w) (hn : w ≠ 0) : StrongBy k (twist P (C (w^2))) P := by
  have h := square_carries A (show quad g 1 by simp [quad]) hw hn
  have e : twist P (C 1) = P := by
    funext x y
    rw [twist, act_one _ _ _ _ _ A.data.two]
  rwa [one_mul,e] at h

omit [Finite F] in
lemma act_nonzero_of_equiv (g J : F ≃ₐ[k] F) (v ζ z : F) (R : E)
    (he : ∀ x, R x = act g J v ζ z x) : z ≠ 0 := by
  intro h
  have e := he 1
  rw [h, act_zero] at e
  exact one_ne_zero ((map_eq_zero_iff R R.injective).mp e)

lemma only_two_candidates (A : AdjModel g J S β ω q v ζ) {u : F}
    (hu : quad g u) (hn : u ≠ 0) (hc : u^chiExp q = -1) :
    Covers k P (twist P (C u)) := by
  intro U hU hPU
  obtain ⟨R,hr,hs⟩ := commutative_ratio A.data.pre hU hPU
  obtain ⟨z,hz,he⟩ := (selfadj_iff_act A R).mp hr
  have hz0 := act_nonzero_of_equiv g J v ζ z R he
  rw [funext he] at hs
  rcases square_or_translate A.data hn hc hz hz0 with ⟨w,hw,hw0,e⟩|⟨w,hw,hw0,e⟩
  · rw [e] at hs
    exact Or.inl ((square_is_strong A hw hw0).symm.trans hs)
  · rw [e] at hs
    exact Or.inr ((square_carries A hu hw hw0).symm.trans hs)

lemma strong_has_positive_character (A : AdjModel g J S β ω q v ζ)
    (hSS : S*S ≠ J) (hS₂ : S*S ≠ 1) (hS₃ : S*S*S ≠ J)
    {z : F} (hz : quad g z) (hn : z ≠ 0) (hs : StrongBy k P (twist P (C z))) :
    z^chiExp q = 1 := by
  have D := A.data
  have hh : StrongBy k P (twist P (actEquiv A hz hn)) := hs
  obtain ⟨M,N,L,h,hr⟩ := strong_to_autotopy (actEquiv A hz hn) hh
  have ha := (D.small _ (quad_fixed A.neg hz).1).1
  obtain ⟨u,hu,hju,hsu,he⟩ := autotopy_square_norm D.two D.beta D.jw D.omega D.jj D.j D.s
    hSS hS₂ hS₃ h ha (v := qImag g ζ z*v) hr
  rw [act_norm A hz] at he
  exact norm_square_character D hu (D.fix u (by rw [hsu,hju])) he

lemma split_of_data (D : BHData g J S β ω q)
    (hSS : S*S ≠ J) (hS₂ : S*S ≠ 1) (hS₃ : S*S*S ≠ J) :
    TwoClasses k P := by
  obtain ⟨v,ζ,A⟩ := adj_model_exists D
  obtain ⟨z,hz,hn,hc⟩ := quadratic_nonsquare D
  let R := actEquiv A hz hn
  have hr : SelfAdj P R := act_selfadj A hz
  refine ⟨twist P R,D.pre,twist_pre D.pre R hr,twist_iso P R,?_,only_two_candidates A hz hn hc⟩
  intro hs
  exact minus_ne_plus D.two (hc.symm.trans (strong_has_positive_character A hSS hS₂ hS₃ hz hn hs))
end

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [CharP F p]

theorem bh_two_classes (e ℓ d : ℕ) (hp : p ≠ 2) (he : 0 < e) (hℓ : 2 < ℓ)
    (hd : admissible ℓ d) (hc : Nat.card F = ((p^e)^ℓ)^2) {β ω : F} (hβ : ¬ IsSquare β)
    (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω) :
    TwoClasses (ZMod p) (bh (p^e) ℓ d β ω) := by
  have D := bh_data p e ℓ d hp he hd hc hβ hω0 hω
  have ho := qAut_order p he hc
  have facts := lag_facts ho hℓ hd hd
  have h := split_of_data D facts.ss facts.tt (cube_ne_bar ho hd.2.2.2)
  have eq : galProduct (qAut F p e ^ ℓ) (qAut F p e ^ d) β ω =
      bh (p^e) ℓ d β ω := funext (fun x => funext (qAut_product p e ℓ d β ω x))
  rwa [eq] at h

#print axioms bh_two_classes
end BH
