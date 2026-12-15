module
public import BHClassSets

@[expose] public section

/-! A representative for each allowed pair (ℓ,d) at a fixed field size. -/
noncomputable section
open scoped Classical
open Finset
namespace BH
abbrev Code := Sigma (fun _ : ℕ => ℕ)

def ordinaryIndex (m : ℕ) : Finset Code := m.divisors.sigma ordinaryCodes
def strongIndex (m : ℕ) : Finset Code := m.divisors.sigma strongCodes

def rep (p m : ℕ) (F : Type*) [Field F] (c : Code) : F → F → F :=
  if h : ∃ P : F → F → F, Presentation p (m/c.fst) c.fst c.snd P
  then Classical.choose h else fun _ _ => 0

lemma strongIndex_mem {m : ℕ} {c : Code} :
    c ∈ strongIndex m ↔ c.fst ∈ m.divisors ∧ admissible c.fst c.snd := by
  rw [strongIndex,mem_sigma,mem_strongCodes]

lemma ordinaryIndex_mem {m : ℕ} {c : Code} :
    c ∈ ordinaryIndex m ↔ c.fst ∈ m.divisors ∧ c.snd ∈ ordinaryCodes c.fst := by
  rw [ordinaryIndex,mem_sigma]

lemma ordinaryIndex_sub {m : ℕ} : ordinaryIndex m ⊆ strongIndex m := by
  intro c h
  obtain ⟨hd,ha⟩ := ordinaryIndex_mem.mp h
  exact strongIndex_mem.mpr ⟨hd,(mem_ordinaryCodes.mp ha).1⟩

variable {F : Type*} [Field F] {p m : ℕ} [Fact p.Prime]
variable {P : F → F → F}

/-- A field of order p^(2m) forces e = m/ℓ in every presentation. -/
lemma presentation_order (hc : Nat.card F = (p^m)^2)
    {e ℓ d : ℕ} (h : Presentation p e ℓ d P) : ℓ ∈ m.divisors ∧ m/ℓ = e := by
  have eq := hc.symm.trans h.2.2.2.1
  rw [← pow_mul p e ℓ] at eq
  have ee : m = e*ℓ := Nat.pow_right_injective (Fact.out : p.Prime).two_le
    (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) eq)
  have hl : 0 < ℓ := lt_trans h.2.2.1.1 h.2.2.1.2.1
  have hm : m ≠ 0 := by rw [ee]; exact mul_ne_zero h.2.1.ne' hl.ne'
  exact ⟨Nat.mem_divisors.mpr ⟨⟨e,ee.trans (Nat.mul_comm _ _)⟩,hm⟩,Nat.div_eq_of_eq_mul_left hl ee⟩

variable [Finite F] [CharP F p]

lemma rep_presented (hp : p ≠ 2) (hc : Nat.card F = (p^m)^2)
    {c : Code} (h : c ∈ strongIndex m) :
    Presentation p (m/c.fst) c.fst c.snd (rep p m F c) := by
  obtain ⟨hd,ha⟩ := strongIndex_mem.mp h
  obtain ⟨hdiv,hm⟩ := Nat.mem_divisors.mp hd
  have he := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdiv) (Nat.pos_of_mem_divisors hd)
  have hc' : Nat.card F = ((p^(m/c.fst))^c.fst)^2 := by
    rw [← pow_mul p, Nat.div_mul_cancel hdiv, hc]
  have ho : Odd (p^(m/c.fst)) := (Fact.out : p.Prime).odd_of_ne_two hp |>.pow
  have hq := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨ω,hωn,hω⟩ := trace_zero_exists ho.pow (Nat.one_le_pow _ _ hq.le) hc'
  obtain ⟨β,hβ⟩ := FiniteField.exists_nonsquare (F := F) (by rw [ringChar.eq F p]; exact hp)
  have hex : ∃ P : F → F → F, Presentation p (m/c.fst) c.fst c.snd P :=
    ⟨_,hp,he,ha,hc',β,ω,hβ,hωn,hω,rfl⟩
  rw [rep,dite_eq_left hex]
  exact Classical.choose_spec hex

variable [Algebra (ZMod p) F]

lemma rep_strong_cover (hp : p ≠ 2) (hc : Nat.card F = (p^m)^2)
    {e ℓ d : ℕ} (h : Presentation p e ℓ d P) :
    ∃ c ∈ strongIndex m, StrongBy (ZMod p) P (rep p m F c) := by
  obtain ⟨hl,he⟩ := presentation_order hc h
  have hi : (⟨ℓ,d⟩ : Code) ∈ strongIndex m := strongIndex_mem.mpr ⟨hl,h.2.2.1⟩
  exact ⟨_,hi,(presentation_strong_iff h (rep_presented hp hc hi)).mpr ⟨he.symm,rfl,rfl⟩⟩

lemma rep_ordinary_cover (hp : p ≠ 2) (hc : Nat.card F = (p^m)^2)
    {e ℓ d : ℕ} (h : Presentation p e ℓ d P) :
    ∃ c ∈ ordinaryIndex m, IsoBy (ZMod p) P (rep p m F c) := by
  obtain ⟨hl,he⟩ := presentation_order hc h
  obtain ⟨a,ha,heq⟩ := code_exists h.2.2.1
  have hi : (⟨ℓ,a⟩ : Code) ∈ ordinaryIndex m := ordinaryIndex_mem.mpr ⟨hl,ha⟩
  exact ⟨_,hi,(presentation_iso_iff h (rep_presented hp hc (ordinaryIndex_sub hi))).mpr
    ⟨he.symm,rfl,heq⟩⟩

lemma rep_strong_unique (hp : p ≠ 2) (hc : Nat.card F = (p^m)^2)
    {c c' : Code} (hi : c ∈ strongIndex m) (hj : c' ∈ strongIndex m)
    (he : StrongBy (ZMod p) (rep p m F c) (rep p m F c')) : c = c' := by
  obtain ⟨l,d⟩ := c
  obtain ⟨l',d'⟩ := c'
  obtain ⟨_,hl,hd⟩ := (presentation_strong_iff (rep_presented hp hc hi)
    (rep_presented hp hc hj)).mp he
  change l = l' at hl
  change d = d' at hd
  rw [hl,hd]

lemma rep_ordinary_unique (hp : p ≠ 2) (hc : Nat.card F = (p^m)^2)
    {c c' : Code} (hi : c ∈ ordinaryIndex m) (hj : c' ∈ ordinaryIndex m)
    (he : IsoBy (ZMod p) (rep p m F c) (rep p m F c')) : c = c' := by
  obtain ⟨l,d⟩ := c
  obtain ⟨l',d'⟩ := c'
  obtain ⟨_,hl,hd⟩ := (presentation_iso_iff (rep_presented hp hc (ordinaryIndex_sub hi))
    (rep_presented hp hc (ordinaryIndex_sub hj))).mp he
  change l = l' at hl
  subst l'
  have eq : d = d' := code_unique (ordinaryIndex_mem.mp hi).2 (ordinaryIndex_mem.mp hj).2 hd
  rw [eq]
end BH
