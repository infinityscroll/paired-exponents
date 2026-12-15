module
public import BHCatalogue

@[expose] public section

/-!
# Aggregate class counts

Fix the characteristic p, an integer m > 0 and the common additive space
of the field with p^(2m) elements. Count ordinary BH classes, strong classes
with BH representatives, all commutative strong classes contained in ordinary
BH classes, and the difference. The odd part r is specified by m = 2^t r.
-/

noncomputable section
open scoped Classical
open Finset
namespace BH
variable {F : Type*} [Field F] [Finite F] {p m r t : ℕ} [Fact p.Prime]
variable [Algebra (ZMod p) F] [CharP F p]

lemma bh_ordinary_image (hp : p ≠ 2) (hc : Nat.card F = (p^m)^2) :
    BHOrdinary p F = ↑((ordinaryIndex m).image (fun c => isoClass p F (rep p m F c))) := by
  ext C
  rw [Finset.mem_coe,mem_image]
  constructor
  · rintro ⟨e,ℓ,d,P,h,rfl⟩
    obtain ⟨c,hi,he⟩ := rep_ordinary_cover hp hc h
    exact ⟨c,hi,isoClass_eq.mpr he.symm⟩
  · rintro ⟨c,hi,rfl⟩
    exact ⟨_,_,_,_,rep_presented hp hc (ordinaryIndex_sub hi),rfl⟩

lemma bh_strong_image (hp : p ≠ 2) (hc : Nat.card F = (p^m)^2) :
    BHStrong p F = ↑((strongIndex m).image (fun c => strongClass p F (rep p m F c))) := by
  ext C
  rw [Finset.mem_coe,mem_image]
  constructor
  · rintro ⟨e,ℓ,d,P,h,rfl⟩
    obtain ⟨c,hi,he⟩ := rep_strong_cover hp hc h
    exact ⟨c,hi,strongClass_eq.mpr he.symm⟩
  · rintro ⟨c,hi,rfl⟩
    exact ⟨_,_,_,_,rep_presented hp hc hi,rfl⟩

lemma bh_all_strong_union (hp : p ≠ 2) (hc : Nat.card F = (p^m)^2) :
    BHAllStrong p F =
      ↑((ordinaryIndex m).biUnion (fun c => splitClasses p F (rep p m F c))) := by
  ext C
  rw [Finset.mem_coe,mem_biUnion]
  constructor
  · rintro ⟨e,ℓ,d,P,Q,h,hq,hi,rfl⟩
    obtain ⟨c,ha,he⟩ := rep_ordinary_cover hp hc h
    exact ⟨c,ha,mem_splitClasses.mpr ⟨Q,hq,he.symm.trans hi,rfl⟩⟩
  · rintro ⟨c,hi,h⟩
    obtain ⟨Q,hq,he,rfl⟩ := mem_splitClasses.mp h
    exact ⟨_,_,_,_,Q,rep_presented hp hc (ordinaryIndex_sub hi),hq,he,rfl⟩

theorem bh_ordinary_count (hp : p ≠ 2) (hm : 0 < m) (hc : Nat.card F = (p^m)^2) :
    (BHOrdinary p F).ncard = m/2 := by
  have hinj : Set.InjOn (fun c => isoClass p F (rep p m F c)) ↑(ordinaryIndex m) :=
    fun _ h _ h' he => rep_ordinary_unique hp hc h h' (isoClass_eq.mp he)
  rw [bh_ordinary_image hp hc, Set.ncard_coe_finset, card_image_iff.mpr hinj,
    ordinaryIndex, card_sigma, ordinary_sum hm]

theorem bh_strong_count (hp : p ≠ 2) (hm : 0 < m) (hc : Nat.card F = (p^m)^2)
    (hr : Odd r) (he : m = 2^t*r) :
    (BHStrong p F).ncard = m-(r+1)/2 := by
  have hinj : Set.InjOn (fun c => strongClass p F (rep p m F c)) ↑(strongIndex m) :=
    fun _ h _ h' he' => rep_strong_unique hp hc h h' (strongClass_eq.mp he')
  rw [bh_strong_image hp hc, Set.ncard_coe_finset, card_image_iff.mpr hinj,
    strongIndex, card_sigma, strong_sum hm hr he]

theorem bh_all_strong_count (hp : p ≠ 2) (hm : 0 < m) (hc : Nat.card F = (p^m)^2) :
    (BHAllStrong p F).ncard = m-1 := by
  have hdis : (↑(ordinaryIndex m) : Set Code).PairwiseDisjoint
      (fun c => splitClasses p F (rep p m F c)) := by
    intro a ha b hb hne
    exact split_disjoint (fun h => hne (rep_ordinary_unique hp hc ha hb h))
  rw [bh_all_strong_union hp hc, Set.ncard_coe_finset, card_biUnion hdis]
  calc
    _ = ∑ c ∈ ordinaryIndex m, splitWeight c.fst :=
      sum_congr rfl (fun c h => split_card (rep_presented hp hc (ordinaryIndex_sub h)))
    _ = ∑ ℓ ∈ m.divisors, (ordinaryCodes ℓ).card * splitWeight ℓ := by
      rw [ordinaryIndex,sum_sigma]
      exact sum_congr rfl (fun _ _ => sum_const_nat (fun _ _ => rfl))
    _ = m-1 := split_sum hm

theorem bh_omitted_count (hp : p ≠ 2) (hm : 0 < m) (hc : Nat.card F = (p^m)^2)
    (hr : Odd r) (he : m = 2^t*r) :
    (BHAllStrong p F \ BHStrong p F).ncard = (r-1)/2 := by
  rw [Set.ncard_sdiff bhStrong_subset, bh_all_strong_count hp hm hc, bh_strong_count hp hm hc hr he]
  have hle : r ≤ m := Nat.le_of_dvd hm ⟨2^t,he.trans (Nat.mul_comm _ _)⟩
  obtain ⟨a,ha⟩ := hr
  omega

/-- All four counts. These count sets of actual classes, allowing all presentations. -/
theorem bh_class_totals (hp : p ≠ 2) (hm : 0 < m) (hc : Nat.card F = p^(2*m))
    (hr : Odd r) (he : m = 2^t*r) :
    (BHOrdinary p F).ncard = m/2 ∧ (BHStrong p F).ncard = m-(r+1)/2 ∧
    (BHAllStrong p F).ncard = m-1 ∧ (BHAllStrong p F \ BHStrong p F).ncard = (r-1)/2 := by
  rw [Nat.mul_comm 2 m,pow_mul] at hc
  exact ⟨bh_ordinary_count hp hm hc,bh_strong_count hp hm hc hr he,
    bh_all_strong_count hp hm hc,bh_omitted_count hp hm hc hr he⟩

#print axioms bh_class_totals
end BH
