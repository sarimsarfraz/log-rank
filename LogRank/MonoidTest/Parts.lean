module

public import LogRank.MonoidTest.Tensor
public import LogRank.CharacterMonoid.Basic

/-!
# Products of slots in an irreducible row

A partial product is again an irreducible character. We record the
equivalence between the character-function condition and equality in
the finite character monoid.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open CharacterMonoid
variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

def Genuine (x : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
    (U : URep G ι), x = U.chi

theorem Simple.genuine (h : Simple P x) : Genuine x := by
  obtain ⟨a,rfl⟩ := h
  let : NeZero (P.dim a) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos a)⟩
  exact ⟨Fin (P.dim a),inferInstance,inferInstance,inferInstance,P.rep a,rfl⟩

omit [Fintype G] in
theorem Genuine.mul (hx : Genuine x) (hy : Genuine y) : Genuine (x*y) := by
  obtain ⟨ι,_,_,_,U,rfl⟩ := hx
  obtain ⟨κ,_,_,_,V,rfl⟩ := hy
  exact ⟨ι × κ,inferInstance,inferInstance,inferInstance,U.tensor V,
    funext fun g => (U.chi_tensor V g).symm⟩

theorem Simple.left (h : Simple P (x*y)) (hx : Genuine x) (hy : Genuine y) : Simple P x := by
  obtain ⟨ι,_,_,_,U,rfl⟩ := hx
  obtain ⟨κ,_,_,_,V,rfl⟩ := hy
  obtain ⟨a,ha⟩ := h
  have hs := (simple_char P (U := U.tensor V)).mpr
    ⟨a,ha.symm.trans (funext fun g => (U.chi_tensor V g).symm)⟩
  obtain ⟨b,hb⟩ := (simple_char P).mp (tensor_left hs)
  exact ⟨b,hb.symm⟩

theorem Simple.right (h : Simple P (x*y)) (hx : Genuine x) (hy : Genuine y) : Simple P y :=
  Simple.left (show Simple P (y*x) by rwa [mul_comm]) hy hx

theorem Simple.two (h : Simple P (x*y*z)) (hx : Simple P x) (hy : Simple P y)
    (hz : Simple P z) : Simple P (x*y) :=
  h.left (hx.genuine.mul hy.genuine) hz.genuine

variable {I : Type} [DecidableEq I]

def part (P : Table G A) (X : I → A) (J : Finset I) : G → ℂ := ∏ i ∈ J, P.chi (X i)

variable {X : I → A} {J K : Finset I}

omit [DecidableEq I] in
@[simp] theorem part_empty : part P X ∅ = 1 := prod_empty

omit [DecidableEq I] in
@[simp] theorem part_singleton (i : I) : part P X {i} = P.chi (X i) := prod_singleton _ _

theorem part_insert {i : I} (hi : i ∉ J) :
    part P X (insert i J) = P.chi (X i) * part P X J := prod_insert hi

theorem part_union (h : Disjoint J K) : part P X (J ∪ K) = part P X J * part P X K :=
  prod_union h

theorem part_sdiff (h : K ⊆ J) : part P X J = part P X K * part P X (J \ K) :=
  by rw [← part_union disjoint_sdiff_self_right,union_sdiff_of_subset h]

theorem genuine_part (P : Table G A) (X : I → A) (J : Finset I) : Genuine (part P X J) := by
  induction J using Finset.induction_on with
  | empty => rw [part_empty]; exact (simple_one P).genuine
  | @insert i J hi ih =>
    rw [part_insert hi]
    exact (simple_chi P _).genuine.mul ih

theorem Simple.subset (h : Simple P (part P X J)) (hk : K ⊆ J) :
    Simple P (part P X K) := by
  rw [part_sdiff hk] at h
  exact h.left (genuine_part ..) (genuine_part ..)

theorem part_key {a : A} :
    (∑ i ∈ J, (Key.letter (X i) : Key P)) = Key.letter a ↔ part P X J = P.chi a := by
  induction J using Finset.induction_on generalizing a with
  | empty =>
    rw [sum_empty,part_empty]
    change (Key.letter P.triv : Key P) = Key.letter a ↔ _
    rw [show (1 : G → ℂ) = P.chi P.triv from funext fun g => (P.chi_triv g).symm,
      P.chi_injective.eq_iff,Key.letter.injEq]
  | @insert i J hi ih =>
    rw [sum_insert hi,part_insert hi]
    constructor
    · cases he : (∑ j ∈ J, (Key.letter (X j) : Key P)) with
      | bad => simp
      | letter b =>
        rw [Key.letter_add,(ih.mp he),eq_comm]
        exact id
    intro h
    have hs : Simple P (P.chi (X i) * part P X J) := ⟨a,h⟩
    obtain ⟨b,hb⟩ := hs.right (simple_chi P _).genuine (genuine_part ..)
    rw [ih.mpr hb,Key.letter_add,← hb]
    exact h.symm

theorem simple_part_iff : Simple P (part P X J) ↔
    (∑ i ∈ J, (Key.letter (X i) : Key P)) ≠ Key.bad := by
  simp only [Simple,← part_key]
  cases (∑ i ∈ J, (Key.letter (X i) : Key P)) <;> simp

variable [Fintype I]

theorem part_compl (J : Finset I) : part P X univ = part P X J * part P X Jᶜ :=
  (prod_mul_prod_compl _ _).symm

theorem part_erase (i : I) :
    part P X univ = part P X (univ.erase i) * P.chi (X i) :=
  (prod_erase_mul _ _ (mem_univ i)).symm

end LogRank.MonoidTest
