module

public import LogRank.MonoidTest.Support
public import LogRank.MonoidRows.Local

/-!
# From local monoid witnesses to algebraic support

The absorbing key is assigned a dummy label so tests are total.
Only nonabsorbing sums enter the algebraic conclusion.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open CharacterMonoid
variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Key P} {J : Finset I}

def label : Key P → A
  | .letter a => a
  | .bad => P.triv

def charVal (k : Key P) : G → ℂ := P.chi (label k)

def row (X : I → Key P) : I → A := fun i => label (X i)

@[simp] theorem label_letter (a : A) : label (Key.letter a : Key P) = a := rfl

@[simp] theorem charVal_letter (a : A) : charVal (Key.letter a : Key P) = P.chi a := rfl

theorem charVal_simple (k : Key P) : Simple P (charVal k) := simple_chi P _

theorem valid_label {k : Key P} (hk : k ≠ Key.bad) : Key.letter (label k) = k := by
  cases k with
  | letter a => rfl
  | bad => exact (hk rfl).elim

theorem valid_left {a b : Key P} (h : a + b ≠ Key.bad) : a ≠ Key.bad :=
  fun he => h (by rw [he,Key.bad_add])

theorem valid_right {a b : Key P} (h : a + b ≠ Key.bad) : b ≠ Key.bad :=
  fun he => h (by rw [he,Key.add_bad])

theorem charVal_add {a b : Key P} (h : a + b ≠ Key.bad) :
    charVal (a+b) = charVal a * charVal b := by
  apply Key.letter_add.mp
  rw [valid_label (valid_left h),valid_label (valid_right h),valid_label h]

omit [Fintype I] in
theorem valid_slot (h : (∑ i ∈ J, X i) ≠ Key.bad) {i : I} (hi : i ∈ J) : X i ≠ Key.bad :=
  valid_left (b := ∑ j ∈ J.erase i, X j) (by rwa [add_sum_erase _ _ hi])

omit [Fintype I] in
theorem row_sum (h : (∑ i ∈ J, X i) ≠ Key.bad) :
    part P (row X) J = charVal (∑ i ∈ J, X i) := by
  apply part_key.mp
  exact (sum_congr rfl (fun i hi => valid_label (valid_slot h hi))).trans (valid_label h).symm

omit [Fintype I] in
theorem row_simple (h : (∑ i ∈ J, X i) ≠ Key.bad) : Simple P (part P (row X) J) := by
  rw [row_sum h]
  exact charVal_simple _

theorem row_total (h : (∑ i, X i) ≠ Key.bad) :
    part P (row X) univ = charVal (∑ i, X i) := row_sum h

theorem row_erase (i : I) (h : (∑ j, X j) ≠ Key.bad) :
    part P (row X) (univ.erase i) = charVal (MonoidRows.rest X i) := by
  exact row_sum (valid_left (b := X i) (by rwa [sum_erase_add _ _ (mem_univ _)]))

variable {Good : Key P → Prop} {a w : Key P}

theorem local_support (i : I) (hgood : ∀ u, Good u → u ≠ Key.bad)
    (ht : (∑ j, X j) = a + w) (hn : MonoidRows.Local Good i X a w)
    (hf : Coeff (charVal a) f) :
    Supported P (row X) (univ.erase i) (f * charVal w) := by
  obtain ⟨x',w',h₁,h₂,he⟩ := hn
  have hv := hgood _ he
  have hv₀ := valid_left hv
  have hv₁ : a + w ≠ Key.bad := by rwa [← ht]
  have hv₂ : w + x' ≠ Key.bad := valid_right (a := a) (by rwa [← add_assoc,← ht])
  have hv₃ : w' + X i ≠ Key.bad := by rwa [← h₂]
  have hv₄ : a + w' ≠ Key.bad := valid_left (b := X i)
    (by rwa [add_assoc,← h₂,← add_assoc,← ht])
  refine duplicate i (charVal_simple a) (charVal_simple w) (charVal_simple x')
    (charVal_simple w') ?_ ?_ ?_ ?_ hf
  · rw [row_total hv₀,ht,charVal_add hv₁]
  · have hm : MonoidRows.rest X i + x' ≠ Key.bad := by rwa [h₁]
    rw [row_erase i hv₀,← charVal_add hm,h₁,charVal_add hv₄]
  · change charVal w * charVal x' = charVal w' * charVal (X i)
    rw [← charVal_add hv₂,h₂,charVal_add hv₃]
  rw [row_total hv₀,← charVal_add hv]
  exact charVal_simple _

theorem supported_of_local (hgood : ∀ u, Good u → u ≠ Key.bad)
    (hs : Good (∑ j, X j)) (ht : (∑ j, X j) = a + w)
    (hn : ∀ i ∉ J, MonoidRows.Local Good i X a w) (hf : Coeff (charVal a) f) :
    Supported P (row X) J (f * charVal w) := by
  have hv := hgood _ hs
  have hx := row_simple hv
  refine supported_of_erases hx ?_ (fun i hi => local_support i hgood ht (hn i hi) hf)
  have he : part P (row X) univ = charVal a * charVal w := by
    rw [row_total hv,ht,charVal_add (by rwa [← ht])]
  rw [he]
  exact hf.mul (charVal_simple w).coeff (charVal_simple a) (charVal_simple w) (by rwa [← he])

theorem usable_support {η : Law (Key P)} {K : ℝ} {dec : Key P → Key P → Key P}
    {j : I} {t : (I → Key P) × (I → Key P)}
    (hgood : ∀ u, Good u → u ≠ Key.bad)
    (ht : (∑ i, t.1 i) = ∑ i, t.2 i)
    (hu : MonoidRows.Usable η K Good dec j t)
    (hf : Coeff (charVal (t.2 j)) f) :
    Supported P (row t.1) (MonoidRows.J η K t.1 (t.2 j))
      (f * charVal (dec (t.2 j) (∑ i, t.1 i))) := by
  rw [hu.2.1]
  exact supported_of_local hgood hu.1
    (ht.trans (add_sum_erase _ t.2 (mem_univ j)).symm) hu.2.2 hf

end LogRank.MonoidTest
