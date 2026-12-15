module
public import BHModel

@[expose] public section

/-!
# The entire adjoint field

For z fixed by g², write z = a + b ζ. The associated self-adjoint is
C(z)x = a x + b v Jx. The norm of z is exactly a² − (b v)J(b v).
-/

noncomputable section
namespace BH
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)

def qReal (g : Γ) (z : F) := (z + g z)/2
def qImag (g : Γ) (ζ z : F) := (z - g z)/(2*ζ)
def quad (g : Γ) (z : F) := g (g z) = z

def act (g J : Γ) (v ζ z : F) : F →ₗ[k] F :=
  qReal g z • LinearMap.id + (qImag g ζ z * v) • J.toAlgHom.toLinearMap

lemma act_apply (g J : Γ) (v ζ z x : F) :
    act g J v ζ z x = qReal g z*x + qImag g ζ z*v*J x := rfl

lemma act_zero (g J : Γ) (v ζ x : F) : act g J v ζ 0 x = 0 := by
  simp [act_apply, qReal, qImag]

lemma act_one (g J : Γ) (v ζ x : F) (h2 : (2:F) ≠ 0) : act g J v ζ 1 x = x := by
  simp [act_apply, qReal, qImag, one_add_one_eq_two, div_self h2]

lemma quad_mul {g : Γ} {z w : F} (hz : quad g z) (hw : quad g w) : quad g (z*w) := by
  unfold quad at *
  rw [map_mul, map_mul, hz, hw]

lemma quad_div {g : Γ} {z w : F} (hz : quad g z) (hw : quad g w) : quad g (z/w) := by
  unfold quad at *
  rw [map_div₀, map_div₀, hz, hw]

lemma quad_inv {g : Γ} {z : F} (hz : quad g z) : quad g z⁻¹ := by
  unfold quad at *
  rw [map_inv₀, map_inv₀, hz]

lemma quad_fixed {g : Γ} {z ζ : F} (hg : g ζ = -ζ) (hz : quad g z) :
    g (qReal g z) = qReal g z ∧ g (qImag g ζ z) = qImag g ζ z := by
  unfold quad at hz
  simp only [qReal, qImag, map_div₀, map_mul, map_sub, map_add, map_ofNat, hz, hg]
  rw [add_comm (g z) z, ← neg_sub z (g z), mul_neg, neg_div_neg_eq]
  exact ⟨rfl,rfl⟩

lemma quad_decompose (g : Γ) (z : F) {ζ : F} (h2 : (2:F) ≠ 0) (hn : ζ ≠ 0) :
    qReal g z + qImag g ζ z * ζ = z := by
  unfold qReal qImag
  field_simp
  ring

lemma quad_encode {g : Γ} {a b ζ : F} (h2 : (2:F) ≠ 0) (hn : ζ ≠ 0)
    (hg : g ζ = -ζ) (ha : g a = a) (hb : g b = b) :
    quad g (a+b*ζ) ∧ qReal g (a+b*ζ) = a ∧ qImag g ζ (a+b*ζ) = b := by
  simp only [quad, qReal, qImag, map_add, map_mul, map_neg, neg_neg, hg, ha, hb]
  refine ⟨trivial, ?_, ?_⟩ <;> field_simp <;> ring

section
variable {g J S : F ≃ₐ[k] F} {β ω v ζ : F} {q : ℕ}

lemma act_norm (A : AdjModel g J S β ω q v ζ) {z : F} (hz : quad g z) :
    (qReal g z)^2 - (qImag g ζ z*v) * J (qImag g ζ z*v) = z*g z := by
  have h := (A.data.small _ (quad_fixed A.neg hz).2).1
  rw [map_mul, h]
  calc
    _ = (qReal g z)^2 - (qImag g ζ z)^2 * (v*J v) := by ring
    _ = _ := by
      rw [A.norm]
      unfold qReal qImag
      have h2 := A.data.two
      have hn := A.zn
      field_simp
      ring

lemma act_mul (A : AdjModel g J S β ω q v ζ) {z w : F} (hw : quad g w) (x : F) :
    act g J v ζ z (act g J v ζ w x) = act g J v ζ (z*w) x := by
  obtain ⟨ha,hb⟩ := quad_fixed A.neg hw
  have hja := (A.data.small _ ha).1
  have hjb := (A.data.small _ hb).1
  have h2 := A.data.two
  have hn := A.zn
  have hh : qReal g (z*w) = qReal g z*qReal g w + qImag g ζ z*qImag g ζ w*(v*J v) := by
    rw [A.norm]
    unfold qReal qImag
    rw [map_mul]
    field_simp
    ring
  have h₁ : qImag g ζ (z*w) = qReal g z*qImag g ζ w + qImag g ζ z*qReal g w := by
    unfold qReal qImag
    rw [map_mul]
    field_simp
    ring
  simp only [act_apply, map_add, map_mul, hja, hjb, jj_apply A.data.jj, hh, h₁]
  ring

lemma act_injective (A : AdjModel g J S β ω q v ζ) {z w : F}
    (he : ∀ x, act g J v ζ z x = act g J v ζ w x) : z = w := by
  have h (x : F) := he x
  simp only [act_apply] at h
  obtain ⟨ha,hb⟩ := separate A.data.two A.data.jw A.data.omega h
  have hi := mul_right_cancel₀ A.vn hb
  have hd := quad_decompose g z A.data.two A.zn
  rw [ha, hi, quad_decompose g w A.data.two A.zn] at hd
  exact hd.symm

def actEquiv (A : AdjModel g J S β ω q v ζ) {z : F} (hz : quad g z) (hn : z ≠ 0) : E where
  toLinearMap := act g J v ζ z
  invFun := act g J v ζ z⁻¹
  left_inv x := by
    change act g J v ζ z⁻¹ (act g J v ζ z x) = x
    rw [act_mul A hz, inv_mul_cancel₀ hn, act_one _ _ _ _ _ A.data.two]
  right_inv x := by
    change act g J v ζ z (act g J v ζ z⁻¹ x) = x
    rw [act_mul A (quad_inv hz), mul_inv_cancel₀ hn, act_one _ _ _ _ _ A.data.two]

lemma actEquiv_apply (A : AdjModel g J S β ω q v ζ) {z : F}
    (hz : quad g z) (hn : z ≠ 0) (x : F) :
    actEquiv A hz hn x = act g J v ζ z x := rfl

variable [Finite F]

lemma act_selfadj (A : AdjModel g J S β ω q v ζ) {z : F} (hz : quad g z) :
    SelfAdj (galProduct J S β ω) (act g J v ζ z) := by
  obtain ⟨ha,hb⟩ := quad_fixed A.neg hz
  obtain ⟨hja,hsa⟩ := A.data.small _ ha
  obtain ⟨hjb,hsb⟩ := A.data.small _ hb
  have h : β*(qImag g ζ z*v) = J β * J (S (qImag g ζ z*v)) := by
    rw [map_mul, map_mul, hsb, hjb]
    linear_combination qImag g ζ z * A.skew
  exact form_adjoint A.data.jj (gal_swap J S) hja hsa h

theorem selfadj_iff_act (A : AdjModel g J S β ω q v ζ) (R : F → F) :
    SelfAdj (galProduct J S β ω) R ↔ ∃ z : F, quad g z ∧ ∀ x, R x = act g J v ζ z x := by
  constructor
  · intro hr
    have D := A.data
    obtain ⟨a,w,hja,hsa,hw,he⟩ := adjoint_form D.jj D.j D.s D.sj D.two D.beta D.jw D.omega hr
    have ha : g a = a := D.fix a (by rw [hsa, hja])
    have hb := skew_ratio_fixed A hw
    obtain ⟨hz,h₁,h₂⟩ := quad_encode D.two A.zn A.neg ha hb
    refine ⟨_,hz,?_⟩
    intro x
    rw [act_apply, h₁, h₂, div_mul_cancel₀ _ A.vn, he]
  · rintro ⟨z,hz,he⟩
    rw [funext he]
    exact act_selfadj A hz
end

#print axioms selfadj_iff_act
end BH
