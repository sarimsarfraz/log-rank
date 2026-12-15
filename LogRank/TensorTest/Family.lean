module

public import LogRank.TensorTest.Product

/-! Products of an arbitrary finite family of independent probes.
Both the sample type and the coordinate type can vary with each factor. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

open Parent

variable {I : Type} [Fintype I] [DecidableEq I] {J : I → Type} {δ ε : ℝ}

def family (P : ∀ i, Probe (J i)) : Probe (∀ i, J i) where
  Ω := ∀ i, (P i).Ω
  p ω := ∏ i, (P i).p (ω i)
  law := by
    refine ⟨fun ω => prod_nonneg fun i _ => (P i).law.1 _, ?_⟩
    rw [← Fintype.prod_sum (fun i a => (P i).p a)]
    simp only [(P _).law.2, prod_const_one]
  g ω j := ∏ i, (P i).g (ω i) (j i)

private def FamilyGood (δ ε : ℝ) (I : Type) [Fintype I] : Prop :=
  ∀ [DecidableEq I] (J : I → Type) [∀ i, Fintype (J i)] (P : ∀ i, Probe (J i)),
    (∀ i, Good (P i) δ ε) →
    Good (family P) (δ ^ Fintype.card I / 2) (Fintype.card I * ε)

private lemma family_empty : FamilyGood δ ε PEmpty := by
  intro _ J _ P _
  let t : ∀ i, J i := fun i => isEmptyElim i
  have ht (j : ∀ i, J i) : j = t := funext fun i => isEmptyElim i
  have he (V : Type) [NormedAddCommGroup V] (v : (∀ i, J i) → V) : energy v = ‖v t‖ ^ 2 :=
    Fintype.sum_eq_single t (fun j h => (h (ht j)).elim)
  have hc (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (v : (∀ i, J i) → V) (ω : (family P).Ω) :
      contract ((family P).g ω) v = v t := by
    rw [contract, Fintype.sum_eq_single t]
    · simp [family]
    exact fun j h => (h (ht j)).elim
  constructor
  · intro V _ _ v
    simp only [hc, avg_const (family P).law, he V, one_mul, le_refl]
  intro V _ _ v hv
  rw [he V] at hv
  have h : ¬ ‖v t‖ ^ 2 ≤ 1 / 2 * ‖v t‖ ^ 2 := by linarith
  simp only [hc, he V, Fintype.card_ofIsEmpty, pow_zero, mark_false h, avg_const (family P).law,
    Nat.cast_zero, zero_mul, le_refl]

private lemma family_option (hd : 0 ≤ δ) (he : 0 ≤ ε) (I : Type) [Fintype I]
    (ih : FamilyGood δ ε I) : FamilyGood δ ε (Option I) := by
  intro _ J _ P hP
  let Q := fun i => P (some i)
  have h := (hP none).tensor (ih _ Q fun i => hP (some i)) hd (by positivity) (by positivity)
  rw [show δ * (δ ^ Fintype.card I / 2) = δ ^ Fintype.card (Option I) / 2 by
      rw [Fintype.card_option, pow_succ]; ring,
    show ε + Fintype.card I * ε = Fintype.card (Option I) * ε by
      rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]; ring] at h
  apply h.reindex (Q := family P) (Equiv.piOptionEquivProd (β := J)).symm
    (Equiv.piOptionEquivProd (β := fun i => (P i).Ω)).symm
  · intro ω
    simp only [family, tensor, Fintype.prod_option, Q]
    rfl
  intro ω j
  simp only [family, tensor, Fintype.prod_option, Q]
  rfl

private lemma family_equiv (α β : Type) [Fintype β] (e : α ≃ β)
    (ih : @FamilyGood δ ε α (Fintype.ofEquiv β e.symm)) : FamilyGood δ ε β := by
  intro _ J _ P hP
  let _ := Fintype.ofEquiv β e.symm
  have h := ih (fun i => J (e i)) (fun i => P (e i)) (fun i => hP _)
  rw [Fintype.card_congr e] at h
  apply h.reindex (Q := family P) (Equiv.piCongrLeft J e) (Equiv.piCongrLeft (fun i => (P i).Ω) e)
  · intro ω
    change (∀ i, (P (e i)).Ω) at ω
    change (∏ i, (P i).p ((Equiv.piCongrLeft (fun i => (P i).Ω) e) ω i)) =
      ∏ i, (P (e i)).p (ω i)
    rw [← e.prod_comp]
    simp only [Equiv.piCongrLeft_apply_apply]
  intro ω j
  change (∀ i, (P (e i)).Ω) at ω
  change (∏ i, (P i).g ((Equiv.piCongrLeft (fun i => (P i).Ω) e) ω i)
    ((Equiv.piCongrLeft J e) j i)) = ∏ i, (P (e i)).g (ω i) (j i)
  rw [← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]

theorem family_good [∀ i, Fintype (J i)] (P : ∀ i, Probe (J i))
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hP : ∀ i, Good (P i) δ ε) :
    Good (family P) (δ ^ Fintype.card I / 2) (Fintype.card I * ε) := by
  have h : FamilyGood δ ε I :=
    Fintype.induction_empty_option (P := FamilyGood δ ε)
      family_equiv family_empty (family_option hd he) I
  exact h J P hP

end LogRank.TensorTest
