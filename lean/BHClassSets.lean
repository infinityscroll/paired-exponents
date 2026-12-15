module
public import BHCountSums

@[expose] public section

/-!
# Actual sets of classes

A class is its set of products on the same additive space. This lets the
counts quantify over products, without identifying products with parameter
tuples by definition.
-/
noncomputable section
open scoped Classical
open Finset
namespace BH

section
variable (p : ℕ) [Fact p.Prime]
variable (F : Type*) [Field F] [Algebra (ZMod p) F]

def isoClass (P : F → F → F) := {Q | IsoBy (ZMod p) P Q}
def strongClass (P : F → F → F) := {Q | StrongBy (ZMod p) P Q}

def BHOrdinary : Set (Set (F → F → F)) :=
  {C | ∃ (e ℓ d : ℕ) (P : F → F → F), Presentation p e ℓ d P ∧ C = isoClass p F P}

def BHStrong : Set (Set (F → F → F)) :=
  {C | ∃ (e ℓ d : ℕ) (P : F → F → F), Presentation p e ℓ d P ∧ C = strongClass p F P}

def BHAllStrong : Set (Set (F → F → F)) :=
  {C | ∃ (e ℓ d : ℕ) (P Q : F → F → F), Presentation p e ℓ d P ∧
       CommPresemifield Q ∧ IsoBy (ZMod p) P Q ∧ C = strongClass p F Q}

def splitClasses [Finite F] (P : F → F → F) : Finset (Set (F → F → F)) :=
  (Set.toFinite {C | ∃ Q : F → F → F, CommPresemifield Q ∧ IsoBy (ZMod p) P Q ∧
    C = strongClass p F Q}).toFinset
end

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
variable {P Q : F → F → F}

lemma isoClass_eq : isoClass p F P = isoClass p F Q ↔ IsoBy (ZMod p) P Q := by
  constructor
  · intro h
    have hh : Q ∈ isoClass p F Q := IsoBy.refl (ZMod p) Q
    rw [← h] at hh
    exact hh
  · intro h
    ext U
    exact ⟨fun hi => h.symm.trans hi,fun hi => h.trans hi⟩

lemma strongClass_eq : strongClass p F P = strongClass p F Q ↔ StrongBy (ZMod p) P Q := by
  constructor
  · intro h
    have hh : Q ∈ strongClass p F Q := StrongBy.refl (ZMod p) Q
    rw [← h] at hh
    exact hh
  · intro h
    ext U
    exact ⟨fun hi => h.symm.trans hi,fun hi => h.trans hi⟩

variable [Finite F]
lemma mem_splitClasses {C : Set (F → F → F)} : C ∈ splitClasses p F P ↔
    ∃ Q : F → F → F, CommPresemifield Q ∧ IsoBy (ZMod p) P Q ∧ C = strongClass p F Q := by
  rw [splitClasses,Set.Finite.mem_toFinset]
  rfl

lemma split_disjoint (hn : ¬IsoBy (ZMod p) P Q) :
    Disjoint (splitClasses p F P) (splitClasses p F Q) := by
  rw [disjoint_left]
  intro C hp hq
  obtain ⟨U,_,hi,rfl⟩ := mem_splitClasses.mp hp
  obtain ⟨V,_,hj,h⟩ := mem_splitClasses.mp hq
  exact hn ((hi.trans (strongClass_eq.mp h).iso).trans hj.symm)

lemma split_single_card (h : SingleClass (ZMod p) P) :
    (splitClasses p F P).card = 1 := by
  have he : splitClasses p F P = {strongClass p F P} := by
    ext C
    rw [mem_splitClasses,mem_singleton]
    constructor
    · rintro ⟨Q,hq,hi,rfl⟩
      exact (strongClass_eq.mpr (h.2 Q hq hi)).symm
    · rintro rfl
      exact ⟨P,h.1,IsoBy.refl _ _,rfl⟩
  rw [he,card_singleton]

lemma split_two_card (h : TwoClasses (ZMod p) P) :
    (splitClasses p F P).card = 2 := by
  obtain ⟨Q,hp,hq,hi,hn,cov⟩ := h
  have he : splitClasses p F P = {strongClass p F P,strongClass p F Q} := by
    ext C
    rw [mem_splitClasses,mem_insert,mem_singleton]
    constructor
    · rintro ⟨U,hu,hiu,rfl⟩
      exact (cov U hu hiu).imp (fun h => (strongClass_eq.mpr h).symm)
        (fun h => (strongClass_eq.mpr h).symm)
    · rintro (rfl|rfl)
      · exact ⟨P,hp,IsoBy.refl _ _,rfl⟩
      · exact ⟨Q,hq,hi,rfl⟩
  rw [he,card_pair (mt strongClass_eq.mp hn)]

variable [CharP F p]

lemma split_card {e ℓ d : ℕ} (h : Presentation p e ℓ d P) :
    (splitClasses p F P).card = splitWeight ℓ := by
  by_cases hl : ℓ = 2
  · subst ℓ
    exact split_single_card h.single
  · have h0 := h.2.2.1.1
    have ht := h.2.2.1.2.1
    rw [splitWeight,ite_eq_right hl]
    exact split_two_card (h.two_classes (by omega))

lemma bhStrong_subset : BHStrong p F ⊆ BHAllStrong p F := by
  rintro C ⟨e,ℓ,d,P,h,rfl⟩
  exact ⟨e,ℓ,d,P,P,h,h.pre,IsoBy.refl _ _,rfl⟩

end BH
