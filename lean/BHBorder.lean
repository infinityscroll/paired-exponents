module
public import BHSplitting

@[expose] public section

/-!
# The exceptional case ℓ = 2

After normalizing β = ω⁻¹, the complementary map is an autotopism. Its
ratio is C(ξ k), with quadratic character −1. Thus the two candidates merge.
-/

noncomputable section
namespace BH
variable {F : Type*} [Field F]

section
variable {K : Type*} [Field K] [Algebra K F]
variable {g J : F ≃ₐ[K] F} {ω ξ k : F} {q : ℕ}

lemma border_model (D : BHData g J g ω⁻¹ ω q) (hξ : g ξ = -ξ) (hJξ : J ξ = ξ)
    (hn : ξ ≠ 0) : AdjModel g J g ω⁻¹ ω q ξ ξ := by
  refine ⟨D,hn,hn,?_,?_,hξ⟩
  · rw [map_inv₀, D.jw, inv_neg, hξ, map_neg, hJξ, neg_mul_neg]
  · rw [hJξ, sq]

lemma border_character (D : BHData g J g ω⁻¹ ω q) (hξ : g ξ = -ξ) (hn : ξ ≠ 0)
    (hk : g k * k = -1) : (ξ*k)^chiExp q = -1 := by
  have hnrm : (ξ*k)*g (ξ*k) = ξ^2 := by
    rw [map_mul, hξ]
    linear_combination -ξ^2 * hk
  have hpow : ξ^(q-1) = -1 := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ, Nat.sub_add_cancel D.q1.le, ← D.gpow, hξ, neg_one_mul]
  rw [D.gpow] at hnrm
  rw [chiExp, pow_mul, pow_succ, mul_comm ((ξ*k)^q), hnrm, ← pow_mul,
    show 2*((q-1)/2) = q-1 by obtain ⟨a,ha⟩ := D.odd; omega, hpow]

lemma border_ratio (D : BHData g J g ω⁻¹ ω q) (hξ : g ξ = -ξ) (hJξ : J ξ = ξ)
    (hn : ξ ≠ 0) (hk : g k * k = -1) (hJk : J k = k)
    (B : F →+* F) (hB : ∀ x, B x = J x) (x : F) :
    N B k ξ x = M B k (act g J ξ ξ (ξ*k) x) := by
  have hjg : J (g k) = g k := by
    have hk0 : k ≠ 0 := by intro e; simp [e] at hk
    apply mul_right_cancel₀ hk0
    calc
      _ = J (g k*k) := by rw [map_mul, hJk]
      _ = g k*k := by rw [hk, map_neg, map_one]
  have h2 := D.two
  have e (y : F) : act g J ξ ξ (ξ*k) y =
      (ξ*k + g (ξ*k))/2*y + (ξ*k - g (ξ*k))/2*J y := by
    rw [act_apply, qReal, qImag]
    field_simp
  simp only [N, M, parts_apply, RingHom.id_apply, e, hB, map_add, map_mul,
    map_div₀, map_ofNat, map_sub, hξ, map_neg, hJξ, hJk, hjg, jj_apply D.jj]
  field_simp
  linear_combination 2*(x-J x) * hk

variable [Finite F]

lemma single_by_ratio (A : AdjModel g J g ω⁻¹ ω q ξ ξ)
    (hξ : g ξ = -ξ) (hn : ξ ≠ 0) (hk : g k * k = -1)
    (hq : quad g (ξ*k))
    (hs : StrongBy K (galProduct J g ω⁻¹ ω)
      (twist (galProduct J g ω⁻¹ ω) (act g J ξ ξ (ξ*k)))) :
    SingleClass K (galProduct J g ω⁻¹ ω) := by
  have hk0 : k ≠ 0 := by intro e; simp [e] at hk
  have hc := border_character A.data hξ hn hk
  have cov := only_two_candidates A hq (mul_ne_zero hn hk0) hc
  refine ⟨A.data.pre,?_⟩
  intro U hU hi
  exact (cov U hU hi).elim id (fun h => hs.trans h)
end

variable [Finite F]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [CharP F p]

lemma border_normalized (e : ℕ) (hp : p ≠ 2) (he : 0 < e)
    (hc : Nat.card F = ((p^e)^2)^2) {ω : F}
    (hβ : ¬ IsSquare ω⁻¹) (hω0 : ω ≠ 0) (hω : ω^((p^e)^2) = -ω) :
    SingleClass (ZMod p) (bh (p^e) 2 1 ω⁻¹ ω) := by
  let g := qAut F p e
  let J := g^2
  let B := qFrob F p e 2
  let T := qFrob F p e 1
  have hB (x : F) : B x = J x :=
    (qFrob_apply p e 2 x).trans (qAut_apply p e 2 x).symm
  have hT (x : F) : T x = g x := by
    simpa only [pow_one] using (qFrob_apply p e 1 x).trans (qAut_apply p e 1 x).symm
  have hd : admissible 2 1 := ⟨by decide, by decide,by decide,⟨1,rfl⟩⟩
  have D : BHData g J g ω⁻¹ ω (p^e) := by
    simpa only [pow_one] using bh_data p e 2 1 hp he hd hc hβ hω0 hω
  obtain ⟨k,ξ,hJk,hJξ,hTk,hTξ,hξ0⟩ := finite_scalars (u := 1)
    D.odd D.q1 (by exact ⟨1,rfl⟩) (by exact ⟨0,rfl⟩) hc
  have hjk : J k = k := by unfold J g; rw [qAut_apply,hJk]
  have hjξ : J ξ = ξ := by unfold J g; rw [qAut_apply,hJξ]
  have hgk : g k * k = -1 := by rw [← hT, qFrob_apply]; exact hTk
  have hgξ : g ξ = -ξ := by rw [← hT, qFrob_apply]; exact hTξ
  have A := border_model D hgξ hjξ hξ0
  have hquad : quad g (ξ*k) := by
    change (g*g) (ξ*k) = ξ*k
    rw [← sq]
    change J (ξ*k) = _
    rw [map_mul,hjξ,hjk]
  have ep : galProduct J g ω⁻¹ ω = bh (p^e) 2 1 ω⁻¹ ω := by
    funext x y
    simpa only [pow_one] using qAut_product p e 2 1 ω⁻¹ ω x y
  rw [← ep]
  apply single_by_ratio A hgξ hξ0 hgk hquad
  have hJJ (x : F) : B (B x) = x := by rw [hB,hB,jj_apply D.jj]
  have hJT (x : F) : B (T x) = T (B x) := by rw [hB,hT,hT,hB,gal_swap J g]
  have hTT (x : F) : T (T x) = B x := by rw [hT,hT,hB,← AlgEquiv.mul_apply,← sq]
  obtain ⟨m,n,l,hm,hn,_,hi⟩ := trace_isotopy B T T k ξ ω D.two hJJ hJT hTT
    (by rw [hB,hjk]) (by rw [hB,hjξ]) (by rw [hT,hgk]) (by rw [hT,hgξ])
    hξ0 (by rw [hB,D.jw]) hω0
  refine autotopy_to_strong (M := overZMod p m) (N := overZMod p n) (L := overZMod p l) ?_ ?_
  · intro x y
    change l _ = galProduct _ _ _ _ (m x) (n y)
    rw [ep, ← product_eq_bh p, ← product_eq_bh p]
    exact hi x y
  · intro x
    change n x = m _
    rw [hn, hm, border_ratio D hgξ hjξ hξ0 hgk hjk B hB]

theorem bh_single_class (e d : ℕ) (hp : p ≠ 2) (he : 0 < e) (hd : admissible 2 d)
    (hc : Nat.card F = ((p^e)^2)^2) {β ω : F} (hβ : ¬ IsSquare β)
    (hω0 : ω ≠ 0) (hω : ω^((p^e)^2) = -ω) :
    SingleClass (ZMod p) (bh (p^e) 2 d β ω) := by
  have hd1 : d = 1 := by obtain ⟨ha,hb,_⟩ := hd; omega
  subst d
  have ho : Odd (p^e) := (Fact.out : p.Prime).odd_of_ne_two hp |>.pow
  have hq := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  have hns : ¬ IsSquare ω⁻¹ := fun h =>
    trace_zero_nonsquare (two_ne_zero p hp) ho hq (show Even 2 from ⟨1,rfl⟩)
      hc hω0 hω (isSquare_inv.mp h)
  have hstrong : StrongBy (ZMod p) (bh (p^e) 2 1 ω⁻¹ ω) (bh (p^e) 2 1 β ω) :=
    (bh_strong_iff p e 2 1 1 hp he hd hd hc ω⁻¹ β ω ω hns hβ hω0 hω hω0 hω).mpr rfl
  exact (border_normalized p e hp he hc hns hω0 hω).transfer
    (bh_presemifield p e 2 1 hp hd.2.2.1 hd.2.2.2 hc β ω hβ hω0 hω) hstrong

#print axioms bh_single_class
end BH
