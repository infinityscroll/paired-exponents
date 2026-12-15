module
public import BHBorder

@[expose] public section

/-! The input-slot invariant and its cardinality, without a fixed choice of q. -/
noncomputable section
namespace BH
variable {F : Type*} [Field F]

def adjCard (P : F → F → F) := Nat.card {R : F → F // SelfAdj P R}

lemma pre_cancel {P : F → F → F} (hp : CommPresemifield P) {a b : F}
    (h : P a 1 = P b 1) : a = b := by
  by_contra hn
  have hz : P (a-b) 1 = 0 := by
    apply add_right_cancel (b := P b 1)
    rw [← hp.2.2.1, sub_add_cancel, h, zero_add]
  exact hp.2.2.2 _ _ (sub_ne_zero.mpr hn) one_ne_zero hz

lemma pair_diagonal {P : F → F → F} (hp : CommPresemifield P)
    {R T : F → F} (h : ∀ x y, P (R x) y = P x (T y)) : R = T := by
  have he : R 1 = T 1 := pre_cancel hp ((h 1 1).trans (hp.1 _ _))
  funext x
  apply pre_cancel hp
  rw [h, ← he, hp.1, h, hp.1]

section
variable {k : Type*} [Field k] [Algebra k F] [Finite F]
local notation "Γ" => (F ≃ₐ[k] F)
local notation "E" => (F ≃ₗ[k] F)
variable {P Q : F → F → F}

lemma adjCard_le (hq : CommPresemifield Q) (hi : IsoBy k P Q) : adjCard P ≤ adjCard Q := by
  obtain ⟨M,N,L,h⟩ := hi
  let conjugate := fun (A : E) (R : F → F) x => A (R (A.symm x))
  have adj {R : F → F} (hr : SelfAdj P R) : SelfAdj Q (conjugate M R) := by
    have hpair (x y : F) : Q (conjugate M R x) y = Q x (conjugate N R y) := by
      have e := congrArg L (hr (M.symm x) (N.symm y))
      rw [h, h, M.apply_symm_apply, N.apply_symm_apply] at e
      exact e
    have he := pair_diagonal hq hpair
    exact fun x y => by rw [hpair, he]
  let f : {R : F → F // SelfAdj P R} → {R : F → F // SelfAdj Q R} :=
    fun R => ⟨conjugate M R.val,adj R.property⟩
  apply Nat.card_le_card_of_injective f
  intro R T e
  apply Subtype.ext
  funext x
  have he := congrFun (congrArg Subtype.val e) (M x)
  change M (R.val (M.symm (M x))) = M (T.val (M.symm (M x))) at he
  rw [M.symm_apply_apply] at he
  exact M.injective he

theorem adjCard_iso (hp : CommPresemifield P) (hq : CommPresemifield Q)
    (hi : IsoBy k P Q) : adjCard P = adjCard Q :=
  Nat.le_antisymm (adjCard_le hq hi) (adjCard_le hp hi.symm)

lemma adjCard_quad {g J S : Γ} {β ω : F} {q : ℕ} (D : BHData g J S β ω q) :
    adjCard (galProduct J S β ω) = Nat.card {z : F // quad g z} := by
  obtain ⟨v,ζ,A⟩ := adj_model_exists D
  let f : {z : F // quad g z} → {R : F → F // SelfAdj (galProduct J S β ω) R} :=
    fun z => ⟨act g J v ζ z.val,act_selfadj A z.property⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro z w he
    exact Subtype.ext (act_injective A (congrFun (congrArg Subtype.val he)))
  · intro R
    obtain ⟨z,hz,he⟩ := (selfadj_iff_act A R.val).mp R.property
    exact ⟨⟨z,hz⟩,Subtype.ext (funext he).symm⟩

omit [Finite F] in
lemma fixed_zpowers (g : Γ) (x : F) :
    x ∈ IntermediateField.fixedField (Subgroup.zpowers g) ↔ g x = x := by
  rw [IntermediateField.mem_fixedField_iff]
  refine ⟨fun h => h g (Subgroup.mem_zpowers _), ?_⟩
  intro hx f hf
  have e (n : ℕ) : (g^n) x = x := by
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed hx n
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
  cases n with
  | ofNat n => exact (by simpa using e n)
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega, zpow_natCast]
    apply (g^(n+1)).injective
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, e]
    rfl

lemma quad_card {g : Γ} {q ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (ho : orderOf g = 2*ℓ) (hc : Nat.card F = (q^ℓ)^2) :
    Nat.card {z : F // quad g z} = q^2 := by
  let K := IntermediateField.fixedField (Subgroup.zpowers (g^2))
  have he : ∀ x : F, quad g x ↔ x ∈ K := by
    intro x
    rw [fixed_zpowers, sq]
    rfl
  have hcK : Nat.card {z : F // quad g z} = Nat.card K :=
    Nat.card_congr (Equiv.subtypeEquivRight he)
  have hr : Module.finrank K F = ℓ := by
    change Module.finrank (IntermediateField.fixedField (Subgroup.zpowers (g^2))) F = ℓ
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
      orderOf_pow_of_dvd (by decide : (2:ℕ) ≠ 0) (by rw [ho]; exact dvd_mul_right _ _), ho]
    omega
  rw [hcK]
  apply Nat.pow_left_injective hℓ
  have h := Module.natCard_eq_pow_finrank (K := K) (V := F)
  rw [hr,hc,← pow_mul,Nat.mul_comm ℓ 2,pow_mul] at h
  exact h.symm
end

variable [Finite F]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [CharP F p]

theorem bh_adj_card (e ℓ d : ℕ) (hp : p ≠ 2) (he : 0 < e) (hd : admissible ℓ d)
    (hc : Nat.card F = ((p^e)^ℓ)^2) {β ω : F} (hβ : ¬ IsSquare β)
    (hω0 : ω ≠ 0) (hω : ω^((p^e)^ℓ) = -ω) :
    adjCard (bh (p^e) ℓ d β ω) = (p^e)^2 := by
  have D := bh_data p e ℓ d hp he hd hc hβ hω0 hω
  have eq : galProduct (qAut F p e ^ ℓ) (qAut F p e ^ d) β ω =
      bh (p^e) ℓ d β ω := funext (fun x => funext (qAut_product p e ℓ d β ω x))
  rw [← eq,adjCard_quad D]
  exact quad_card (ne_of_gt (lt_trans hd.1 hd.2.1)) (qAut_order p he hc) hc

#print axioms bh_adj_card
end BH
