module
public import BHResidues

@[expose] public section

/-! Summing the three weights over divisors, including the exceptional divisor 2. -/
noncomputable section
open scoped Classical
open Finset
namespace BH

lemma local_counts {ℓ : ℕ} (hl : 0 < ℓ) :
    (2*(ordinaryCodes ℓ).card + (if 1 = ℓ then 1 else 0) =
      ℓ.totient + (if 2 = ℓ then 1 else 0)) ∧
    (2*(strongCodes ℓ).card + (if Odd ℓ then ℓ.totient else 0) +
      (if 1 = ℓ then 1 else 0) = 2*ℓ.totient) ∧
    ((ordinaryCodes ℓ).card * splitWeight ℓ + (if 1 = ℓ then 1 else 0) = ℓ.totient) := by
  obtain ⟨ha,hb,hc,hd⟩ := small_counts
  by_cases h1 : ℓ = 1
  · subst ℓ
    simp [ha,hb]
  by_cases h2 : ℓ = 2
  · subst ℓ
    simp [hc,hd,splitWeight,Nat.odd_iff]
  have h3 : 2 < ℓ := by omega
  simp only [splitWeight, ite_eq_right h2, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), add_zero]
  rcases Nat.even_or_odd ℓ with he|ho
  · obtain ⟨h₁,h₂⟩ := even_counts h3 he
    rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
    omega
  · obtain ⟨h₁,h₂⟩ := odd_counts (by omega) ho
    rw [ite_eq_left ho, h₁]
    omega

lemma odd_divisor_sum {m r t : ℕ} (hr : Odd r) (he : m = 2^t*r) :
    (∑ ℓ ∈ m.divisors, if Odd ℓ then ℓ.totient else 0) = r := by
  have hr0 : r ≠ 0 := by obtain ⟨u,hu⟩ := hr; omega
  have hm : m ≠ 0 := by rw [he]; exact mul_ne_zero (pow_ne_zero _ (by decide)) hr0
  have eq : m.divisors.filter Odd = r.divisors := by
    ext ℓ
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    refine ⟨?_,?_⟩
    · rintro ⟨⟨h,_⟩,ho⟩
      rw [he] at h
      exact ⟨((Nat.coprime_two_right.mpr ho).pow_right t).dvd_of_dvd_mul_left h,hr0⟩
    · rintro ⟨h,_⟩
      exact ⟨⟨h.trans (by rw [he]; exact dvd_mul_left _ _),hm⟩,
        Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr hr).of_dvd_left h)⟩
  rw [← sum_filter,eq,Nat.sum_totient]

lemma ordinary_sum {m : ℕ} (hm : 0 < m) :
    (∑ ℓ ∈ m.divisors, (ordinaryCodes ℓ).card) = m/2 := by
  have h := sum_congr (s₁ := m.divisors) rfl
    (fun ℓ hℓ => (local_counts (Nat.pos_of_mem_divisors hℓ)).1)
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,sum_ite_eq,
    ite_eq_left h1,Nat.sum_totient] at h
  split at h <;> omega

lemma strong_sum {m r t : ℕ} (hm : 0 < m) (hr : Odd r) (he : m = 2^t*r) :
    (∑ ℓ ∈ m.divisors, (strongCodes ℓ).card) = m-(r+1)/2 := by
  have h := sum_congr (s₁ := m.divisors) rfl
    (fun ℓ hℓ => (local_counts (Nat.pos_of_mem_divisors hℓ)).2.1)
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_ite_eq,
    ite_eq_left h1,Nat.sum_totient,odd_divisor_sum hr he] at h
  omega

lemma split_sum {m : ℕ} (hm : 0 < m) :
    (∑ ℓ ∈ m.divisors, (ordinaryCodes ℓ).card * splitWeight ℓ) = m-1 := by
  have h := sum_congr (s₁ := m.divisors) rfl
    (fun ℓ hℓ => (local_counts (Nat.pos_of_mem_divisors hℓ)).2.2)
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left h1,Nat.sum_totient] at h
  omega

end BH
