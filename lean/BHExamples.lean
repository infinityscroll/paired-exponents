module
public import BHFixedTotals

@[expose] public section

/-! Explicit instances of the class counts, obtained from the general theorems. -/
noncomputable section
namespace BH

theorem galois_field_counts (p m : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hm : 0 < m) :
    ∃ t r : ℕ, Odd r ∧ m = 2^t*r ∧
      (BHOrdinary p (GaloisField p (2*m))).ncard = m/2 ∧
      (BHStrong p (GaloisField p (2*m))).ncard = m-(r+1)/2 ∧
      (BHAllStrong p (GaloisField p (2*m))).ncard = m-1 ∧
      (BHAllStrong p (GaloisField p (2*m)) \ BHStrong p (GaloisField p (2*m))).ncard = (r-1)/2 := by
  obtain ⟨t,r,hr,he⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  exact ⟨t,r,hr,he,bh_class_totals hp hm (GaloisField.card p (2*m) (by omega)) hr he⟩

theorem fixed_counts_6561 :
    (FixedOrdinary 3 1 4 (GaloisField 3 8)).ncard = 1 ∧
    (FixedStrong 3 1 4 (GaloisField 3 8)).ncard = 2 ∧
    (FixedAllStrong 3 1 4 (GaloisField 3 8)).ncard = 2 := by
  have h := bh_fixed_totals (p := 3) (e := 1) (ℓ := 4) (by decide) (by decide) (by decide)
    (GaloisField.card 3 8 (by decide))
  have ht : Nat.totient 4 = 2 := by decide
  rw [ht,ite_eq_right (by decide : (4:ℕ) ≠ 2),ite_eq_left (show Even 4 from ⟨2,rfl⟩)] at h
  exact h

theorem aggregate_counts_6561 :
    (BHOrdinary 3 (GaloisField 3 8)).ncard = 2 ∧
    (BHStrong 3 (GaloisField 3 8)).ncard = 3 ∧
    (BHAllStrong 3 (GaloisField 3 8)).ncard = 3 ∧
    (BHAllStrong 3 (GaloisField 3 8) \ BHStrong 3 (GaloisField 3 8)).ncard = 0 :=
  bh_class_totals (p := 3) (m := 4) (r := 1) (t := 2) (by decide) (by decide)
    (GaloisField.card 3 8 (by decide)) ⟨0,rfl⟩ rfl

theorem aggregate_counts_729 :
    (BHOrdinary 3 (GaloisField 3 6)).ncard = 1 ∧
    (BHStrong 3 (GaloisField 3 6)).ncard = 1 ∧
    (BHAllStrong 3 (GaloisField 3 6)).ncard = 2 ∧
    (BHAllStrong 3 (GaloisField 3 6) \ BHStrong 3 (GaloisField 3 6)).ncard = 1 :=
  bh_class_totals (p := 3) (m := 3) (r := 3) (t := 0) (by decide) (by decide)
    (GaloisField.card 3 6 (by decide)) ⟨1,rfl⟩ rfl

#print axioms galois_field_counts
#print axioms fixed_counts_6561
#print axioms aggregate_counts_6561
#print axioms aggregate_counts_729
end BH
