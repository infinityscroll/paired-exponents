module
public import BHDivision

@[expose] public section

/-!
# Explicit failure of the congruence condition

The conclusion ruled out is the "only if" direction of Theorem 4.1 in
https://doi.org/10.1016/j.ffa.2018.06.001 (also arXiv:1805.01637v1).
Both multiplications in the counterexample are proved to be commutative
presemifields on the same finite additive group.
-/

noncomputable section
namespace BH

def admissible (ℓ d : ℕ) : Prop :=
  0 < d ∧ d < ℓ ∧ Nat.Coprime d ℓ ∧ Odd (d+ℓ)

def fengLiAlternative (q ℓ d d' : ℕ) : Prop :=
  d' = d ∨ (q % 4 = 1 ∧ d' = ℓ - d ∧ Even ℓ)

def counterexample (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (q ℓ d d' : ℕ) : Prop :=
  2 < ℓ ∧ Nat.card F = (q^ℓ)^2 ∧ admissible ℓ d ∧ admissible ℓ d' ∧
  ¬ fengLiAlternative q ℓ d d' ∧
  ∃ β ω : F, ¬ IsSquare β ∧ ω ≠ 0 ∧ ω^(q^ℓ) = -ω ∧
    CommPresemifield (bh q ℓ d β ω) ∧ CommPresemifield (bh q ℓ d' β ω) ∧
    ∃ m n l : F ≃ₗ[ZMod p] F, ∀ x y,
      l (bh q ℓ d β ω x y) = bh q ℓ d' β ω (m x) (n y)

theorem counterexample_family (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (e ℓ d : ℕ) (hp : p ≠ 2) (he : 0 < e) (hq : (p^e) % 4 = 3)
    (hl : Even ℓ) (hl2 : 2 < ℓ) (hd : Odd d) (hlt : d < ℓ) (hg : Nat.Coprime d ℓ)
    (hc : Nat.card F = ((p^e)^ℓ)^2) :
    counterexample F p (p^e) ℓ d (ℓ-d) := by
  obtain ⟨β,ω,hβ,h0,hω,hiso⟩ := finite_complement_exists p e ℓ d hp he hl hd hlt hc
  have hd0 : 0 < d := by obtain ⟨a, ha⟩ := hd; omega
  have hg' := (Nat.coprime_self_sub_left hlt.le).mpr hg
  have hd' := Nat.Even.sub_odd hlt.le hl hd
  have hne : ℓ-d ≠ d := by
    intro h
    have hv : d ∣ ℓ := ⟨2, by omega⟩
    have hd1 := (Nat.gcd_eq_left hv).symm.trans hg.gcd_eq_one
    omega
  refine ⟨hl2, hc, ⟨hd0, hlt, hg, hd.add_even hl⟩,
    ⟨by omega, by omega, hg', hd'.add_even hl⟩,
    ?_, β, ω, hβ, h0, hω, ?_, ?_, hiso⟩
  · simp [fengLiAlternative, hne, hq]
  · exact bh_presemifield p e ℓ d hp hg (hd.add_even hl) hc β ω hβ h0 hω
  · exact bh_presemifield p e ℓ (ℓ-d) hp hg' (hd'.add_even hl) hc β ω hβ h0 hω

theorem counterexample_6561 : counterexample (GaloisField 3 8) 3 3 4 1 3 := by
  exact counterexample_family (GaloisField 3 8) 3 1 4 1 (by decide) (by decide)
    (by decide) ⟨2, rfl⟩ (by decide) ⟨0, rfl⟩ (by decide) (by decide)
    (GaloisField.card 3 8 (by decide))

/-- Formal negation of the necessity statement at q=3, ℓ=4, d=1, d'=3. -/
theorem not_feng_li_6561 :
    ¬ (∀ β ω : GaloisField 3 8,
      ¬ IsSquare β → ω ≠ 0 → ω^81 = -ω →
      CommPresemifield (bh 3 4 1 β ω) → CommPresemifield (bh 3 4 3 β ω) →
      (∃ m n l : GaloisField 3 8 ≃ₗ[ZMod 3] GaloisField 3 8, ∀ x y,
        l (bh 3 4 1 β ω x y) = bh 3 4 3 β ω (m x) (n y)) →
      (3 : ℕ) = 1 ∨ ((3 : ℕ) % 4 = 1 ∧ (3 : ℕ) = 4 - 1 ∧ Even (4 : ℕ))) := by
  intro h
  obtain ⟨_, _, _, _, halt, β, ω, hβ, h0, hω, h1, h3, he⟩ := counterexample_6561
  exact halt (h β ω hβ h0 hω h1 h3 he)

#print axioms counterexample_family
#print axioms counterexample_6561
#print axioms not_feng_li_6561
end BH
