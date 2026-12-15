module

public import LogRank.MonoidTest.Parts

/-!
# Algebraic support and duplication

Support on J means multiplication of a coefficient on J by the
character of the complementary slots. Duplicating a slot gives
two factorizations of the same function. Their common factor
removes that slot. Repeat to remove every weak slot.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → A} {J K : Finset I}

def Supported (P : Table G A) (X : I → A) (J : Finset I) (f : G → ℂ) : Prop :=
  ∃ r, Coeff (part P X J) r ∧ f = r * part P X Jᶜ

theorem Simple.part (hs : Simple P (MonoidTest.part P X univ)) (J : Finset I) :
    Simple P (MonoidTest.part P X J) := hs.subset (subset_univ J)

theorem Supported.coeff (hf : Supported P X J f) (hs : Simple P (part P X univ)) :
    Coeff (part P X univ) f := by
  obtain ⟨r,hr,rfl⟩ := hf
  rw [part_compl J]
  exact hr.mul (hs.part Jᶜ).coeff (hs.part J) (hs.part Jᶜ) (by rwa [← part_compl J])

theorem supported_univ (hf : Coeff (part P X univ) f) : Supported P X univ f :=
  ⟨f,hf,by simp⟩

theorem supported_zero (P : Table G A) (X : I → A) (J : Finset I) : Supported P X J 0 :=
  ⟨0,coeff_zero _,by rw [zero_mul]⟩

theorem Supported.smul (hf : Supported P X J f) (a : ℂ) : Supported P X J (a • f) := by
  obtain ⟨r,hr,rfl⟩ := hf
  exact ⟨a • r,hr.smul a,by rw [smul_mul_assoc]⟩

theorem Supported.add (hf : Supported P X J f) (hh : Supported P X J h) :
    Supported P X J (f+h) := by
  obtain ⟨r,hr,rfl⟩ := hf
  obtain ⟨s,hs,rfl⟩ := hh
  exact ⟨r+s,hr.add hs,by rw [add_mul]⟩

theorem supported_sum {T : Type} (s : Finset T) (F : T → G → ℂ)
    (hf : ∀ t ∈ s, Supported P X J (F t)) : Supported P X J (∑ t ∈ s, F t) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact supported_zero ..
  | @insert t s ht ih =>
    rw [sum_insert ht]
    exact (hf _ (mem_insert_self ..)).add (ih fun u hu => hf _ (mem_insert_of_mem hu))

theorem erase_compl (i : I) : (Finset.univ.erase i)ᶜ = {i} := by
  ext t
  simp

theorem part_cut (P : Table G A) (X : I → A) {i : I} (hi : i ∈ J) :
    part P X (Finset.univ.erase i) = part P X (J.erase i) * part P X Jᶜ := by
  have h : Disjoint (J.erase i) Jᶜ := disjoint_left.mpr fun t ht h =>
    (mem_compl.mp h) (mem_of_mem_erase ht)
  rw [← part_union h]
  congr 1
  ext t
  by_cases ht : t = i
  · subst t; simp [hi]
  simp [ht]
  exact em _

theorem Supported.erase (hf : Supported P X J f) (hs : Simple P (part P X Finset.univ))
    {i : I} (hi : i ∈ J) (hh : Supported P X (Finset.univ.erase i) f) :
    Supported P X (J.erase i) f := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hh⟩ := hh
  have he : part P X J = part P X (J.erase i) * P.chi (X i) :=
    (prod_erase_mul _ _ hi).symm
  have hz : part P X (J.erase i)ᶜ = P.chi (X i) * part P X Jᶜ := by
    have ht : (J.erase i)ᶜ = insert i Jᶜ := by ext t; simp
    rw [ht,part_insert (by simpa using hi)]
  rw [erase_compl,part_singleton] at hh
  rw [he] at ha
  rw [part_cut P X hi] at hb
  have h₁ := hs.part J
  have h₂ := hs.part (Finset.univ.erase i)
  have h₃ := hs
  rw [he] at h₁
  rw [part_cut P X hi] at h₂
  rw [part_compl J,he] at h₃
  obtain ⟨r,hr,heq⟩ := common_factor (hs.part (J.erase i)) (simple_chi P _) (hs.part Jᶜ)
    h₁ h₂ h₃ ha hb (hf.symm.trans hh)
  exact ⟨r,hr,by rw [hf,heq,hz,mul_assoc]⟩

theorem supported_of_erases (hs : Simple P (part P X univ)) (hf : Coeff (part P X univ) f)
    (h : ∀ i ∉ J, Supported P X (univ.erase i) f) : Supported P X J f := by
  have he (K : Finset I) (hk : K ⊆ Jᶜ) : Supported P X Kᶜ f := by
    induction K using Finset.induction_on with
    | empty => rw [compl_empty]; exact supported_univ hf
    | @insert i K hi ih =>
      have h₁ : K ⊆ Jᶜ := (subset_insert i K).trans hk
      have h₂ := mem_compl.mp (hk (mem_insert_self i K))
      have h₃ : (insert i K)ᶜ = Kᶜ.erase i := by ext t; simp
      rw [h₃]
      exact (ih h₁).erase hs (mem_compl.mpr hi) (h i h₂)
  simpa only [compl_compl] using he Jᶜ (Subset.refl _)

/-- Pointwise equality after duplication implies support away from i. -/
theorem duplicate (i : I) {a w x' w' : G → ℂ}
    (ha : Simple P a) (hw : Simple P w) (hx' : Simple P x') (hw' : Simple P w')
    (ht : part P X univ = a*w)
    (ht' : part P X (univ.erase i) * x' = a*w')
    (hc : w*x' = w'*P.chi (X i))
    (he : Simple P (part P X univ * x')) (hf : Coeff a f) :
    Supported P X (univ.erase i) (f*w) := by
  have hs := he.left (genuine_part ..) hx'.genuine
  have h₁ := hs
  rw [part_erase i] at h₁
  have h₂ := he
  rw [part_erase i,mul_right_comm] at h₂
  have h₃ := h₂.left ((genuine_part ..).mul hx'.genuine) (simple_chi P _).genuine
  have hu : Coeff (part P X (univ.erase i) * P.chi (X i)) (f*w) := by
    rw [← part_erase,ht]
    exact hf.mul hw.coeff ha hw (by rwa [← ht])
  have hv : Coeff (part P X (univ.erase i) * x') (f*w') := by
    rw [ht']
    exact hf.mul hw'.coeff ha hw' (by rwa [← ht'])
  obtain ⟨r,hr,hr'⟩ := common_factor (hs.part _) (simple_chi P _) hx' h₁ h₃
    (by rwa [← part_erase]) hu hv (by rw [mul_assoc,hc,← mul_assoc])
  exact ⟨r,hr,by rw [erase_compl,part_singleton,hr']⟩

end LogRank.MonoidTest
