module
public import BHRepresentatives

@[expose] public section

/-! Counting admissible residues and selecting exactly one per complementary pair. -/
noncomputable section
open scoped Classical
open Finset
namespace BH

def residues (ℓ : ℕ) := (range ℓ).filter (fun d => ℓ.Coprime d)
def strongCodes (ℓ : ℕ) := (range ℓ).filter (admissible ℓ)
def ordinaryCodes (ℓ : ℕ) := (strongCodes ℓ).filter (fun d => Odd ℓ ∨ d ≤ ℓ-d)
def splitWeight (ℓ : ℕ) := if ℓ = 2 then 1 else 2

lemma mem_strongCodes {ℓ d : ℕ} : d ∈ strongCodes ℓ ↔ admissible ℓ d := by
  rw [strongCodes,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩

lemma mem_ordinaryCodes {ℓ d : ℕ} :
    d ∈ ordinaryCodes ℓ ↔ admissible ℓ d ∧ (Odd ℓ ∨ d ≤ ℓ-d) := by
  rw [ordinaryCodes,mem_filter,mem_strongCodes]

lemma mem_residues {ℓ d : ℕ} : d ∈ residues ℓ ↔ d < ℓ ∧ ℓ.Coprime d := by
  rw [residues,mem_filter,mem_range]

lemma residue_pos {ℓ d : ℕ} (hl : 1 < ℓ) (hd : d ∈ residues ℓ) : 0 < d := by
  have hc := (mem_residues.mp hd).2
  by_contra! h
  rw [show d = 0 by omega,Nat.coprime_zero_right] at hc
  omega

lemma complement_residue {ℓ d : ℕ} (hl : 1 < ℓ) (hd : d ∈ residues ℓ) : ℓ-d ∈ residues ℓ := by
  have hpos := residue_pos hl hd
  obtain ⟨hdlt,hc⟩ := mem_residues.mp hd
  exact mem_residues.mpr ⟨by omega,((Nat.coprime_self_sub_left hdlt.le).mpr hc.symm).symm⟩

lemma code_exists {ℓ d : ℕ} (hd : admissible ℓ d) :
    ∃ a ∈ ordinaryCodes ℓ, d = a ∨ d+a = ℓ := by
  by_cases h : Odd ℓ ∨ d ≤ ℓ-d
  · exact ⟨d,mem_ordinaryCodes.mpr ⟨hd,h⟩,Or.inl rfl⟩
  · push Not at h
    have he : Even ℓ := h.1
    have ht := hd.2.1
    exact ⟨ℓ-d,mem_ordinaryCodes.mpr ⟨complementary_admissible hd he,Or.inr (by omega)⟩,
      Or.inr (by omega)⟩

lemma code_unique {ℓ d d' : ℕ} (hd : d ∈ ordinaryCodes ℓ) (hd' : d' ∈ ordinaryCodes ℓ)
    (h : d = d' ∨ d+d' = ℓ) : d = d' := by
  obtain ⟨⟨_,_,_,ho⟩,ha⟩ := mem_ordinaryCodes.mp hd
  obtain ⟨⟨_,_,_,ho'⟩,ha'⟩ := mem_ordinaryCodes.mp hd'
  rw [Nat.odd_iff] at ho ho' ha ha'
  omega

lemma half_filter {s : Finset ℕ} (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ)
    (hm : ∀ d ∈ s, f d ∈ s) (hinv : ∀ d ∈ s, f (f d) = d)
    (hswap : ∀ d ∈ s, p (f d) ↔ ¬p d) :
    2*(s.filter p).card = s.card := by
  have h : (s.filter p).card = (s.filter (fun d => ¬p d)).card := by
    refine card_bij' (fun d _ => f d) (fun d _ => f d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hm d hd,fun h => (hswap d hd).mp h hp⟩
    · intro d hd
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hm d hd,(hswap d hd).mpr hp⟩
    · intro d hd
      exact hinv d (mem_filter.mp hd).1
    · intro d hd
      exact hinv d (mem_filter.mp hd).1
  have e := card_filter_add_card_filter_not (s := s) p
  rw [two_mul]
  rw [← h] at e
  exact e

lemma even_codes {ℓ : ℕ} (hl : 1 < ℓ) (he : Even ℓ) : strongCodes ℓ = residues ℓ := by
  ext d
  rw [mem_strongCodes]
  constructor
  · intro h
    exact mem_residues.mpr ⟨h.2.1,h.2.2.1.symm⟩
  · intro h
    have hx := residue_pos hl h
    obtain ⟨ht,hc⟩ := mem_residues.mp h
    have hodd : Odd d := Nat.coprime_two_right.mp
      (hc.symm.of_dvd_right he.two_dvd)
    exact ⟨hx,ht,hc.symm,hodd.add_even he⟩

lemma odd_counts {ℓ : ℕ} (hl : 1 < ℓ) (ho : Odd ℓ) :
    ordinaryCodes ℓ = strongCodes ℓ ∧ 2*(strongCodes ℓ).card = ℓ.totient := by
  have hs : strongCodes ℓ = (residues ℓ).filter (fun d => Odd (d+ℓ)) := by
    ext d
    rw [mem_strongCodes,mem_filter]
    constructor
    · intro h
      exact ⟨mem_residues.mpr ⟨h.2.1,h.2.2.1.symm⟩,h.2.2.2⟩
    · rintro ⟨h,he⟩
      have ht := mem_residues.mp h
      exact ⟨residue_pos hl h,ht.1,ht.2.symm,he⟩
  constructor
  · ext d
    simp only [mem_ordinaryCodes,mem_strongCodes,ho,true_or,and_true]
  · rw [hs]
    change _ = (residues ℓ).card
    apply half_filter (fun d => Odd (d+ℓ)) (fun d => ℓ-d) (fun _ hd => complement_residue hl hd)
    · intro d hd
      exact Nat.sub_sub_self (mem_residues.mp hd).1.le
    · intro d hd
      have ht := (mem_residues.mp hd).1
      simp only [Nat.odd_iff] at ho ⊢
      omega

lemma even_counts {ℓ : ℕ} (hl : 2 < ℓ) (he : Even ℓ) :
    (strongCodes ℓ).card = ℓ.totient ∧ 2*(ordinaryCodes ℓ).card = ℓ.totient := by
  have hs : (strongCodes ℓ).card = ℓ.totient := by rw [even_codes (by omega) he]; rfl
  refine ⟨hs,?_⟩
  rw [ordinaryCodes,← hs]
  apply half_filter (fun d => Odd ℓ ∨ d ≤ ℓ-d) (fun d => ℓ-d)
  · intro d hd
    exact mem_strongCodes.mpr (complementary_admissible (mem_strongCodes.mp hd) he)
  · intro d hd
    exact Nat.sub_sub_self (mem_strongCodes.mp hd).2.1.le
  · intro d hd
    have ha := mem_strongCodes.mp hd
    have hn := diff_complement ha hl
    have ht := ha.2.1
    rw [Nat.even_iff] at he
    simp only [Nat.odd_iff]
    omega

lemma small_counts :
    (strongCodes 1).card = 0 ∧ (ordinaryCodes 1).card = 0 ∧
    (strongCodes 2).card = 1 ∧ (ordinaryCodes 2).card = 1 := by
  have h1 : strongCodes 1 = ∅ := by
    ext d
    rw [mem_strongCodes]
    simp only [admissible,notMem_empty,iff_false]
    omega
  have h2 : strongCodes 2 = {1} := by
    ext d
    rw [mem_strongCodes, mem_singleton]
    constructor
    · rintro ⟨h₁,h₂,_⟩
      omega
    · rintro rfl
      exact ⟨by decide,by decide,by decide,⟨1,rfl⟩⟩
  simp [ordinaryCodes,h1,h2,Finset.filter_singleton]
end BH
