module
public import BHTotals

@[expose] public section

/-! Counts with the prime power q = p^e and ℓ fixed. -/
noncomputable section
open scoped Classical
open Finset
namespace BH

section
variable (p e ℓ : ℕ) [Fact p.Prime] (F : Type*) [Field F]

def fixedRep (d : ℕ) : F → F → F := rep p (e*ℓ) F ⟨ℓ,d⟩

variable [Algebra (ZMod p) F]

def FixedOrdinary : Set (Set (F → F → F)) :=
  {C | ∃ (d : ℕ) (P : F → F → F), Presentation p e ℓ d P ∧ C = isoClass p F P}

def FixedStrong : Set (Set (F → F → F)) :=
  {C | ∃ (d : ℕ) (P : F → F → F), Presentation p e ℓ d P ∧ C = strongClass p F P}

def FixedAllStrong : Set (Set (F → F → F)) :=
  {C | ∃ (d : ℕ) (P Q : F → F → F), Presentation p e ℓ d P ∧
       CommPresemifield Q ∧ IsoBy (ZMod p) P Q ∧ C = strongClass p F Q}
end

variable {F : Type*} [Field F] [Finite F] {p e ℓ : ℕ} [Fact p.Prime] [CharP F p]

lemma fixed_presented (hp : p ≠ 2) (he : 0 < e) (hc : Nat.card F = ((p^e)^ℓ)^2)
    {d : ℕ} (hd : admissible ℓ d) :
    Presentation p e ℓ d (fixedRep p e ℓ F d) := by
  have hl := lt_trans hd.1 hd.2.1
  have hm := mul_ne_zero he.ne' hl.ne'
  have h : (⟨ℓ,d⟩ : Code) ∈ strongIndex (e*ℓ) := strongIndex_mem.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hm⟩,hd⟩
  rw [← pow_mul p e ℓ] at hc
  have hrep := rep_presented hp hc h
  change Presentation p (e*ℓ/ℓ) ℓ d (fixedRep p e ℓ F d) at hrep
  rwa [Nat.mul_div_cancel _ hl] at hrep

variable [Algebra (ZMod p) F]

lemma fixed_iso_unique (hp : p ≠ 2) (he : 0 < e) (hc : Nat.card F = ((p^e)^ℓ)^2)
    {d d' : ℕ} (hd : d ∈ ordinaryCodes ℓ) (hd' : d' ∈ ordinaryCodes ℓ)
    (hi : IsoBy (ZMod p) (fixedRep p e ℓ F d) (fixedRep p e ℓ F d')) : d = d' := by
  have h := fixed_presented hp he hc (mem_ordinaryCodes.mp hd).1
  have h' := fixed_presented hp he hc (mem_ordinaryCodes.mp hd').1
  exact code_unique hd hd' ((presentation_iso_iff h h').mp hi).2.2

lemma fixed_iso_cover (hp : p ≠ 2) (he : 0 < e) (hc : Nat.card F = ((p^e)^ℓ)^2)
    {d : ℕ} {P : F → F → F} (h : Presentation p e ℓ d P) :
    ∃ a ∈ ordinaryCodes ℓ, IsoBy (ZMod p) P (fixedRep p e ℓ F a) := by
  obtain ⟨a,ha,heq⟩ := code_exists h.2.2.1
  have h' := fixed_presented hp he hc (mem_ordinaryCodes.mp ha).1
  exact ⟨a,ha,(presentation_iso_iff h h').mpr ⟨rfl,rfl,heq⟩⟩

lemma fixed_code_counts (hp : p ≠ 2) (he : 0 < e) (hc : Nat.card F = ((p^e)^ℓ)^2) :
    (FixedOrdinary p e ℓ F).ncard = (ordinaryCodes ℓ).card ∧
    (FixedStrong p e ℓ F).ncard = (strongCodes ℓ).card ∧
    (FixedAllStrong p e ℓ F).ncard = (ordinaryCodes ℓ).card * splitWeight ℓ := by
  let R := fixedRep p e ℓ F
  have hrep (d : ℕ) (hd : d ∈ ordinaryCodes ℓ) : Presentation p e ℓ d (R d) :=
    fixed_presented hp he hc (mem_ordinaryCodes.mp hd).1
  refine ⟨?_,?_,?_⟩
  · have h : FixedOrdinary p e ℓ F =
        ↑((ordinaryCodes ℓ).image (fun d => isoClass p F (R d))) := by
      ext C
      rw [Finset.mem_coe,mem_image]
      constructor
      · rintro ⟨d,P,h,rfl⟩
        obtain ⟨a,ha,hi⟩ := fixed_iso_cover hp he hc h
        exact ⟨a,ha,isoClass_eq.mpr hi.symm⟩
      · rintro ⟨d,hd,rfl⟩
        exact ⟨d,_,hrep d hd,rfl⟩
    rw [h,Set.ncard_coe_finset]
    exact card_image_iff.mpr (fun _ ha _ hb h =>
      fixed_iso_unique hp he hc ha hb (isoClass_eq.mp h))
  · have h : FixedStrong p e ℓ F =
        ↑((strongCodes ℓ).image (fun d => strongClass p F (R d))) := by
      ext C
      rw [Finset.mem_coe,mem_image]
      constructor
      · rintro ⟨d,P,h,rfl⟩
        have hh := fixed_presented hp he hc h.2.2.1
        exact ⟨d,mem_strongCodes.mpr h.2.2.1,strongClass_eq.mpr
          ((presentation_strong_iff hh h).mpr ⟨rfl,rfl,rfl⟩)⟩
      · rintro ⟨d,hd,rfl⟩
        exact ⟨d,_,fixed_presented hp he hc (mem_strongCodes.mp hd),rfl⟩
    rw [h,Set.ncard_coe_finset]
    apply card_image_iff.mpr
    intro a ha b hb hab
    have h₁ := fixed_presented hp he hc (mem_strongCodes.mp ha)
    have h₂ := fixed_presented hp he hc (mem_strongCodes.mp hb)
    exact ((presentation_strong_iff h₁ h₂).mp (strongClass_eq.mp hab)).2.2
  · have h : FixedAllStrong p e ℓ F =
        ↑((ordinaryCodes ℓ).biUnion (fun d => splitClasses p F (R d))) := by
      ext C
      rw [Finset.mem_coe,mem_biUnion]
      constructor
      · rintro ⟨d,P,Q,h,hq,hi,rfl⟩
        obtain ⟨a,ha,hj⟩ := fixed_iso_cover hp he hc h
        exact ⟨a,ha,mem_splitClasses.mpr ⟨Q,hq,hj.symm.trans hi,rfl⟩⟩
      · rintro ⟨d,hd,h⟩
        obtain ⟨Q,hq,hi,rfl⟩ := mem_splitClasses.mp h
        exact ⟨d,_,_,hrep d hd,hq,hi,rfl⟩
    have dis : (↑(ordinaryCodes ℓ) : Set ℕ).PairwiseDisjoint
        (fun d => splitClasses p F (R d)) := by
      intro a ha b hb hne
      exact split_disjoint (fun hi => hne (fixed_iso_unique hp he hc ha hb hi))
    rw [h,Set.ncard_coe_finset,card_biUnion dis]
    exact sum_const_nat (fun d hd => split_card (hrep d hd))

theorem bh_fixed_totals (hp : p ≠ 2) (he : 0 < e) (hl : 1 < ℓ)
    (hc : Nat.card F = ((p^e)^ℓ)^2) :
    (FixedOrdinary p e ℓ F).ncard = (if ℓ = 2 then 1 else ℓ.totient/2) ∧
    (FixedStrong p e ℓ F).ncard = (if Even ℓ then ℓ.totient else ℓ.totient/2) ∧
    (FixedAllStrong p e ℓ F).ncard = ℓ.totient := by
  obtain ⟨ha,hb,hc'⟩ := fixed_code_counts hp he hc
  obtain ⟨hx,hy,hz⟩ := local_counts (show 0 < ℓ by omega)
  rw [ha,hb,hc']
  simp only [Nat.even_iff]
  simp only [Nat.odd_iff] at hy
  have h1 : 1 ≠ ℓ := by omega
  simp only [ite_eq_right h1, add_zero] at hx hy hz
  by_cases h2 : ℓ = 2
  · subst ℓ
    rw [Nat.totient_two] at hx hy hz ⊢
    simp at hx hy hz ⊢
    omega
  · simp only [ite_eq_right (Ne.symm h2)] at hx
    rw [ite_eq_right h2]
    split at hy <;> split <;> omega

#print axioms bh_fixed_totals
end BH
