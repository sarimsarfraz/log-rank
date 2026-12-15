module
public import LogRank.Heat.Words

/-!
# Additivity along a dominated random word

At each insertion the sum of the other coordinates is independent of the
inserted letter under the product law. Applying the finite dissipation
estimate and returning to the actual law gives an explicit total error.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat.Kernel
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η) (T : Grid)
  {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  (p : ∀ i, Law (X i)) (z : ∀ i, X i → G)

def deviation (t : ℕ) (S : Finset I) (a : I → G) : ℝ :=
  |(∑ i ∈ S, W.D t (a i)) - W.D t (∑ i ∈ S, a i)|

omit [Fintype I] in
theorem deviation_insert (t : ℕ) (S : Finset I) {i : I} (hi : i ∉ S) (a : I → G) :
    W.deviation t (insert i S) a ≤ W.deviation t S a +
      W.defect t (∑ j ∈ S, a j) (a i) := by
  rw [deviation,deviation,defect,sum_insert hi,sum_insert hi,add_comm (a i)]
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  ring

omit [Fintype I] [DecidableEq I] [AddCommGroup G] in
theorem projected_dom {M : ℝ} (hd : ∀ i q, (p i).push (z i) q ≤ M * η q) :
    ∀ i a, p i a ≤ M * η (z i a) :=
  fun i a => ((p i).le_push _ a).trans (hd i _)

theorem insert_cost (S : Finset I) {i : I} (hi : i ∉ S) {M : ℝ} (hM : 1 ≤ M)
    (hd : ∀ i q, (p i).push (z i) q ≤ M * η q) :
    T.law.E (fun u => (tensor p).E (fun x =>
      W.defect (T.time u) (∑ j ∈ S, z j (x j)) (z i (x i)))) ≤ M * T.err (budget p M) := by
  let h (x : ∀ i, X i) := ∑ j ∈ S, z j (x j)
  have he (u : T.Index) : (tensor p).E (fun x =>
      W.defect (T.time u) (h x) (z i (x i))) ≤
      M * (tensor p).E (fun x => η.E (W.defect (T.time u) (h x))) := by
    rw [E_tensor_update p i,← E_mul_left]
    refine (tensor p).E_mono fun x _ => ?_
    have hc (a : X i) : h (Function.update x i a) = h x := by
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
    simp only [hc,Function.update_self]
    rw [← E_push (p i) (z i) (W.defect _ _)]
    exact E_dom _ η (hd i) (fun _ => abs_nonneg _)
  have hl := T.law.E_mono
    (f := fun u => (tensor p).E (fun x => W.defect (T.time u) (h x) (z i (x i))))
    (g := fun u => M * (tensor p).E (fun x => η.E (W.defect (T.time u) (h x))))
    (fun u _ => he u)
  refine hl.trans ?_
  rw [E_mul_left,E_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hM)
  refine ((tensor p).E_mono (g := fun x => T.err (W.D 1 (h x)))
    (fun x _ => W.additivity T (h x))).trans ?_
  refine (T.E_err_le _ (f := fun x => W.D 1 (h x)) (fun _ => W.D_nonneg le_rfl _)).trans ?_
  exact T.err_mono (W.word_reference p z S hM (projected_dom p z hd))

theorem reference_additivity (S : Finset I) {M : ℝ} (hM : 1 ≤ M)
    (hd : ∀ i q, (p i).push (z i) q ≤ M * η q) :
    T.law.E (fun u => (tensor p).E (fun x =>
      W.deviation (T.time u) S (fun i => z i (x i)))) ≤ S.card * (M * T.err (budget p M)) := by
  induction S using Finset.induction_on with
  | empty => simp [deviation]
  | @insert i S hi ih =>
    have h := T.law.E_mono
      (f := fun u => (tensor p).E (fun x =>
        W.deviation (T.time u) (insert i S) (fun i => z i (x i))))
      (g := fun u => (tensor p).E (fun x =>
        W.deviation (T.time u) S (fun i => z i (x i)) +
        W.defect (T.time u) (∑ j ∈ S, z j (x j)) (z i (x i))))
      (fun u _ => (tensor p).E_mono fun x _ =>
        W.deviation_insert _ S hi (fun i => z i (x i)))
    simp only [E_add] at h
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact h.trans (add_le_add ih (W.insert_cost T p z S hi hM hd))

/-- Explicit counterpart of (7), allowing non-identical alphabets
and arbitrary projections into one common finite abelian group. -/
theorem actual_additivity (μ : Law (∀ i, X i)) {C M : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hμ : ∀ x, μ x ≤ C * tensor p x) (hd : ∀ i q, (p i).push (z i) q ≤ M * η q) :
    T.law.E (fun u => μ.E (fun x =>
      W.deviation (T.time u) univ (fun i => z i (x i)))) ≤
      C * (Fintype.card I * (M * T.err (budget p M))) := by
  have h := W.reference_additivity T p z univ hM hd
  rw [card_univ] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hC)
  rw [← E_mul_left]
  exact T.law.E_mono fun _ _ => μ.E_dom _ hμ (fun _ => abs_nonneg _)

end LogRank.Heat.Kernel
