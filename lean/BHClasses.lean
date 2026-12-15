module
public import BHCharacter

@[expose] public section

/-!
# Commutative strong classes inside an isotopy class

All products are taken on the same additive vector space. The statements
"one" and "two" include existence of representatives, inequivalence in the
two-class case, and coverage of all commutative presemifield isotopes.
-/
noncomputable section
namespace BH
variable {F : Type*} [Field F]

def twist (P : F → F → F) (R : F → F) (x y : F) := P (R x) y

section
variable (k : Type*) [Field k] [Algebra k F]
local notation "E" => (F ≃ₗ[k] F)
local notation "Op" => (F → F → F)

def IsoBy (P Q : Op) : Prop := ∃ M N L : E, ∀ x y, L (P x y) = Q (M x) (N y)
def StrongBy (P Q : Op) : Prop := ∃ M L : E, ∀ x y, L (P x y) = Q (M x) (M y)

def Covers (P Q : Op) : Prop :=
  ∀ U : Op, CommPresemifield U → IsoBy k P U → StrongBy k P U ∨ StrongBy k Q U

def SingleClass (P : Op) : Prop :=
  CommPresemifield P ∧ ∀ U : Op, CommPresemifield U → IsoBy k P U → StrongBy k P U

def SecondClass (P Q : Op) : Prop :=
  CommPresemifield P ∧ CommPresemifield Q ∧ IsoBy k P Q ∧ ¬ StrongBy k P Q ∧ Covers k P Q

def TwoClasses (P : Op) : Prop := ∃ Q : Op, SecondClass k P Q
end

section
variable {k : Type*} [Field k] [Algebra k F]
local notation "E" => (F ≃ₗ[k] F)
local notation "Op" => (F → F → F)
variable {P Q U : F → F → F}

lemma IsoBy.refl (k : Type*) [Field k] [Algebra k F] (P : Op) : IsoBy k P P :=
  ⟨.refl k F,.refl k F,.refl k F,fun _ _ => rfl⟩

lemma StrongBy.refl (k : Type*) [Field k] [Algebra k F] (P : Op) : StrongBy k P P :=
  ⟨.refl k F,.refl k F,fun _ _ => rfl⟩

lemma IsoBy.symm (h : IsoBy k P Q) : IsoBy k Q P := by
  obtain ⟨M,N,L,h⟩ := h
  exact ⟨M.symm,N.symm,L.symm,fun x y => by
    rw [← LinearEquiv.eq_symm_apply, LinearEquiv.symm_symm, h, M.apply_symm_apply, N.apply_symm_apply]⟩

lemma StrongBy.symm (h : StrongBy k P Q) : StrongBy k Q P := by
  obtain ⟨M,L,h⟩ := h
  exact ⟨M.symm,L.symm,fun x y => by
    rw [← LinearEquiv.eq_symm_apply, LinearEquiv.symm_symm, h, M.apply_symm_apply, M.apply_symm_apply]⟩

lemma IsoBy.trans (h : IsoBy k P Q) (h' : IsoBy k Q U) : IsoBy k P U := by
  obtain ⟨M,N,L,h⟩ := h
  obtain ⟨M',N',L',h'⟩ := h'
  exact ⟨M.trans M',N.trans N',L.trans L',
    fun x y => by simp only [LinearEquiv.trans_apply,h,h']⟩

lemma StrongBy.trans (h : StrongBy k P Q) (h' : StrongBy k Q U) : StrongBy k P U := by
  obtain ⟨M,L,h⟩ := h
  obtain ⟨M',L',h'⟩ := h'
  exact ⟨M.trans M',L.trans L',fun x y => by simp only [LinearEquiv.trans_apply,h,h']⟩

lemma StrongBy.iso (h : StrongBy k P Q) : IsoBy k P Q := by
  obtain ⟨M,L,h⟩ := h
  exact ⟨M,M,L,h⟩

lemma SingleClass.transfer (h : SingleClass k P) (hq : CommPresemifield Q)
    (hpq : StrongBy k P Q) : SingleClass k Q :=
  ⟨hq, fun U hu hi => hpq.symm.trans (h.2 U hu (hpq.iso.trans hi))⟩

lemma TwoClasses.represent (h : TwoClasses k P) (hq : CommPresemifield Q)
    (hi : IsoBy k P Q) (hn : ¬ StrongBy k P Q) : SecondClass k P Q := by
  obtain ⟨U,hp,hu,hiu,hnu,hc⟩ := h
  have hq' := (hc Q hq hi).resolve_left hn
  refine ⟨hp,hq,hi,hn,?_⟩
  intro W hw hiw
  exact (hc W hw hiw).imp_right (fun h => hq'.symm.trans h)

lemma twist_pre (hp : CommPresemifield P) (R : E) (hr : SelfAdj P R) :
    CommPresemifield (twist P R) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    rw [twist, hr, hp.1, twist]
  · intro x y z
    exact hp.2.1 _ _ _
  · intro x y z
    rw [twist, map_add, hp.2.2.1]
    rfl
  · intro x y hx hy
    exact hp.2.2.2 _ _ ((map_ne_zero_iff R R.injective).mpr hx) hy

lemma twist_iso (P : Op) (R : E) : IsoBy k P (twist P R) :=
  ⟨R.symm,.refl k F,.refl k F,fun x y => by
    change P x y = P (R (R.symm x)) y
    rw [R.apply_symm_apply]⟩

lemma commutative_ratio (hp : CommPresemifield P) (hu : CommPresemifield U)
    (h : IsoBy k P U) : ∃ R : E, SelfAdj P R ∧ StrongBy k (twist P R) U := by
  obtain ⟨M,N,L,h⟩ := h
  let R := N.trans M.symm
  have e (x y : F) : L (P (R x) y) = U (N x) (N y) := by
    simp only [R, LinearEquiv.trans_apply, h, M.apply_symm_apply]
  refine ⟨R,?_,N,L,e⟩
  intro x y
  apply L.injective
  rw [e, hu.1, hp.1 x (R y), e]

lemma strong_to_autotopy (R : E) (h : StrongBy k P (twist P R)) :
    ∃ M N L : E, (∀ x y, L (P x y) = P (M x) (N y)) ∧ ∀ x, N x = M (R x) := by
  obtain ⟨N,L,h⟩ := h.symm
  refine ⟨R.symm.trans N,N,L,?_,?_⟩
  · intro x y
    have e := h (R.symm x) y
    rw [twist, R.apply_symm_apply] at e
    exact e
  · intro x
    rw [LinearEquiv.trans_apply, R.symm_apply_apply]

lemma autotopy_to_strong {M N L : E} {R : F → F}
    (h : ∀ x y, L (P x y) = P (M x) (N y)) (hr : ∀ x, N x = M (R x)) :
    StrongBy k P (twist P R) := by
  have hh : StrongBy k (twist P R) P :=
    ⟨N,L,fun x y => by rw [twist, h, ← hr]⟩
  exact hh.symm
end
end BH
