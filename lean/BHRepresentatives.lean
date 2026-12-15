module
public import BHAdjCard

@[expose] public section

/-!
# Classification across presentations and representation of the split classes

The prime p and underlying finite field F are fixed. Both e and ℓ may vary
between presentations. The predicate HasBHRepresentative quantifies over all
of them, as well as over the two coefficients.
-/

noncomputable section
namespace BH
variable {F : Type*} [Field F]
local notation "Op" => (F → F → F)

def Presentation (p e ℓ d : ℕ) (P : Op) : Prop :=
  p ≠ 2 ∧ 0 < e ∧ admissible ℓ d ∧ Nat.card F = ((p^e)^ℓ)^2 ∧
  ∃ β ω : F, ¬ IsSquare β ∧ ω ≠ 0 ∧ ω^((p^e)^ℓ) = -ω ∧ P = bh (p^e) ℓ d β ω

def HasBHRepresentative (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (P : Op) : Prop :=
  ∃ (e ℓ d : ℕ) (Q : Op), Presentation p e ℓ d Q ∧ StrongBy (ZMod p) P Q

variable [Finite F]
variable {p e e' ℓ ℓ' d d' : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [CharP F p]
variable {P Q : F → F → F}

omit [Algebra (ZMod p) F] in
lemma Presentation.pre (h : Presentation p e ℓ d P) : CommPresemifield P := by
  obtain ⟨hp,_,hd,hc,β,ω,hβ,hn,hw,rfl⟩ := h
  exact bh_presemifield p e ℓ d hp hd.2.2.1 hd.2.2.2 hc β ω hβ hn hw

lemma Presentation.card (h : Presentation p e ℓ d P) : adjCard P = (p^e)^2 := by
  obtain ⟨hp,he,hd,hc,β,ω,hβ,hn,hw,rfl⟩ := h
  exact bh_adj_card p e ℓ d hp he hd hc hβ hn hw

theorem presentation_invariants (h : Presentation p e ℓ d P) (h' : Presentation p e' ℓ' d' Q)
    (hi : IsoBy (ZMod p) P Q) : e = e' ∧ ℓ = ℓ' := by
  have h1 := adjCard_iso h.pre h'.pre hi
  rw [h.card,h'.card] at h1
  have inj := Nat.pow_right_injective (Fact.out : p.Prime).two_le
  have he := inj (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) h1)
  subst e'
  have h2 := h.2.2.2.1.symm.trans h'.2.2.2.1
  have hq := Nat.one_lt_pow h.2.1.ne' (Fact.out : p.Prime).one_lt
  exact ⟨rfl,Nat.pow_right_injective hq (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) h2)⟩

theorem presentation_iso_iff (h : Presentation p e ℓ d P) (h' : Presentation p e' ℓ' d' Q) :
    IsoBy (ZMod p) P Q ↔ e = e' ∧ ℓ = ℓ' ∧ (d = d' ∨ d+d' = ℓ) := by
  have hh : e = e' → ℓ = ℓ' →
      (IsoBy (ZMod p) P Q ↔ d = d' ∨ d+d' = ℓ) := by
    rintro rfl rfl
    obtain ⟨hp,he,hd,hc,β,ω,hβ,hn,hw,rfl⟩ := h
    obtain ⟨_,_,hd',_,β',ω',hβ',hn',hw',rfl⟩ := h'
    exact bh_isotopy_iff p _ _ d d' hp he hd hd' hc β β' ω ω' hβ hβ' hn hw hn' hw'
  constructor
  · intro hi
    obtain ⟨he,hl⟩ := presentation_invariants h h' hi
    exact ⟨he,hl,(hh he hl).mp hi⟩
  · rintro ⟨he,hl,hd⟩
    exact (hh he hl).mpr hd

theorem presentation_strong_iff (h : Presentation p e ℓ d P) (h' : Presentation p e' ℓ' d' Q) :
    StrongBy (ZMod p) P Q ↔ e = e' ∧ ℓ = ℓ' ∧ d = d' := by
  have hh : e = e' → ℓ = ℓ' → (StrongBy (ZMod p) P Q ↔ d = d') := by
    rintro rfl rfl
    obtain ⟨hp,he,hd,hc,β,ω,hβ,hn,hw,rfl⟩ := h
    obtain ⟨_,_,hd',_,β',ω',hβ',hn',hw',rfl⟩ := h'
    exact bh_strong_iff p _ _ d d' hp he hd hd' hc β β' ω ω' hβ hβ' hn hw hn' hw'
  constructor
  · intro hs
    obtain ⟨he,hl⟩ := presentation_invariants h h' hs.iso
    exact ⟨he,hl,(hh he hl).mp hs⟩
  · rintro ⟨he,hl,hd⟩
    exact (hh he hl).mpr hd

lemma Presentation.two_classes (h : Presentation p e ℓ d P) (hl : 2 < ℓ) :
    TwoClasses (ZMod p) P := by
  obtain ⟨hp,he,hd,hc,β,ω,hβ,hn,hw,rfl⟩ := h
  exact bh_two_classes p e ℓ d hp he hl hd hc hβ hn hw

lemma Presentation.single (h : Presentation p e 2 d P) : SingleClass (ZMod p) P := by
  obtain ⟨hp,he,hd,hc,β,ω,hβ,hn,hw,rfl⟩ := h
  exact bh_single_class p e d hp he hd hc hβ hn hw

omit [Finite F] [Fact p.Prime] [Algebra (ZMod p) F] [CharP F p] in
lemma complementary_admissible (hd : admissible ℓ d) (hl : Even ℓ) : admissible ℓ (ℓ-d) := by
  obtain ⟨h0,ht,hg,ho⟩ := hd
  have hg' := (Nat.coprime_self_sub_left ht.le).mpr hg
  have hod : Odd d := by rw [Nat.odd_iff] at ho ⊢; rw [Nat.even_iff] at hl; omega
  exact ⟨by omega,by omega,hg',(Nat.Even.sub_odd ht.le hl hod).add_even hl⟩

omit [Finite F] [Fact p.Prime] [Algebra (ZMod p) F] [CharP F p] in
lemma diff_complement (hd : admissible ℓ d) (hl : 2 < ℓ) : d ≠ ℓ-d := by
  intro h
  obtain ⟨h0,ht,hg,_⟩ := hd
  have h1 := hg.eq_one_of_dvd (show d ∣ ℓ from ⟨2,by omega⟩)
  omega

/-- A complement in the family supplies the second strong class when ℓ is even. -/
theorem complement_represents (h : Presentation p e ℓ d P) (hl : 2 < ℓ) (he : Even ℓ) :
    ∃ U : Op, Presentation p e ℓ (ℓ-d) U ∧ SecondClass (ZMod p) P U := by
  have hd := h.2.2.1
  have he' : ∃ U : Op, Presentation p e ℓ (ℓ-d) U := by
    obtain ⟨hp,h0,_,hc,β,ω,hβ,hn,hw,_⟩ := h
    exact ⟨_,hp,h0,complementary_admissible hd he,hc,β,ω,hβ,hn,hw,rfl⟩
  obtain ⟨U,hU⟩ := he'
  refine ⟨U,hU,(h.two_classes hl).represent hU.pre ?_ ?_⟩
  · exact (presentation_iso_iff h hU).mpr ⟨rfl,rfl,Or.inr (Nat.add_sub_of_le hd.2.1.le)⟩
  · intro hs
    exact diff_complement hd hl ((presentation_strong_iff h hU).mp hs).2.2

theorem second_representative_iff (h : Presentation p e ℓ d P) (hl : 2 < ℓ)
    (hs : SecondClass (ZMod p) P Q) : HasBHRepresentative p Q ↔ Even ℓ := by
  obtain ⟨_,_,hi,hn,cov⟩ := hs
  constructor
  · rintro ⟨e',ℓ',d',U,hU,hq⟩
    obtain ⟨he,hl',halt⟩ := (presentation_iso_iff h hU).mp (hi.trans hq.iso)
    subst ℓ'
    have hs' : d ≠ d' := by
      intro eq
      exact hn (((presentation_strong_iff h hU).mpr ⟨he,rfl,eq⟩).trans hq.symm)
    have hsum := halt.resolve_left hs'
    have h₁ := h.2.2.1.2.2.2
    have h₂ := hU.2.2.1.2.2.2
    rw [Nat.odd_iff] at h₁ h₂
    rw [Nat.even_iff]
    omega
  · intro he
    obtain ⟨U,hU,_,hu,hiu,hnu,_⟩ := complement_represents h hl he
    exact ⟨e,ℓ,ℓ-d,U,hU,(cov U hu hiu).resolve_left hnu⟩

/-- The split classification, including the representative count, in one statement. -/
theorem bh_class_split (h : Presentation p e ℓ d P) :
    (ℓ = 2 → SingleClass (ZMod p) P) ∧
    (2 < ℓ → TwoClasses (ZMod p) P ∧
      ∀ Q : Op, SecondClass (ZMod p) P Q → (HasBHRepresentative p Q ↔ Even ℓ)) := by
  constructor
  · rintro rfl
    exact h.single
  · intro hl
    exact ⟨h.two_classes hl,fun _ hs => second_representative_iff h hl hs⟩

#print axioms presentation_iso_iff
#print axioms presentation_strong_iff
#print axioms bh_class_split
end BH
