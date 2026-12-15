module

public import LogRank.TensorTest.Grid

/-! A block of size `j` uses `j` independent Rademacher sums and
`j` independent uniform coefficients from `{0, …, j-1}`. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

open Parent Fusion

variable {I V : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {j : ℕ}

def block (I : Type) [Fintype I] [DecidableEq I] (hj : 0 < j) : Probe I where
  Ω := (Fin j → I → Bool) × (Fin j → Fin j)
  p ω := iid (iid fair) ω.1 * iid (uniform j) ω.2
  law := law_pair (law_iid (law_iid law_fair)) (law_iid (law_uniform hj))
  g ω i := ∑ r, ((ω.2 r).val : ℝ) * sign (ω.1 r i)

/-- Failure bound for a single block. -/
def err (j : ℕ) : ℝ := (13 / 16 : ℝ) ^ j + 1 / j

lemma err_nn (j : ℕ) : 0 ≤ err j := by unfold err; positivity

lemma block_contract (hj : 0 < j) (ω : Fin j → I → Bool) (t : Fin j → Fin j) (v : I → V) :
    contract ((block I hj).g (ω, t)) v = grid (fun r => signedSum v univ (ω r)) t := by
  simp only [block, contract, grid, signedSum, sum_smul, mul_smul, smul_sum]
  rw [sum_comm]

lemma block_avg (hj : 0 < j) (v : I → V) (F : V → ℝ) :
    avg (block I hj).p (fun x => F (contract ((block I hj).g x) v)) =
      avg (iid (iid fair)) (fun ω : Fin j → I → Bool =>
        avg (iid (uniform j)) (fun t => F (grid (fun r => signedSum v univ (ω r)) t))) := by
  rw [← avg_pair]
  apply avg_ext
  rintro ⟨ω, t⟩
  rw [block_contract]

lemma block_energy (j : ℕ) (v : I → V) :
    avg (iid (iid fair)) (fun ω : Fin j → I → Bool =>
      energy (fun r => signedSum v univ (ω r))) = j * energy v := by
  unfold energy
  rw [avg_sum]
  simp only [avg_coord (law_iid law_fair) _ (fun a => ‖signedSum v univ a‖ ^ 2),
    (sign_moments v univ).1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma block_bounded (I : Type) [Fintype I] [DecidableEq I] (hj : 0 < j) :
    Bounded (block I hj) ((j : ℝ) ^ 4) := by
  intro V _ _ v
  rw [block_avg hj v (fun x => ‖x‖ ^ 2)]
  calc
    _ ≤ avg (iid (iid fair)) (fun ω : Fin j → I → Bool =>
        (j : ℝ) ^ 3 * energy (fun r => signedSum v univ (ω r))) := by
      apply avg_mono (law_iid (law_iid law_fair))
      intro ω
      exact (avg_mono (law_iid (law_uniform hj)) (grid_norm _)).trans_eq
        (avg_const (law_iid (law_uniform hj)) _)
    _ = _ := by rw [avg_smul, block_energy]; ring

lemma all_iid {A : Type} [Fintype A] (p : A → ℝ) (F : A → Prop) (j : ℕ) :
    avg (iid p) (fun ω : Fin j → A => mark (∀ r, F (ω r))) =
      (avg p (fun a => mark (F a))) ^ j := by
  have he (ω : Fin j → A) : mark (∀ r, F (ω r)) = ∏ r, mark (F (ω r)) := by
    by_cases h : ∀ r, F (ω r)
    · simp only [mark_true h, mark_true (h _), prod_const_one]
    rw [mark_false h]
    obtain ⟨r, hr⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ r) (mark_false hr)).symm
  simp only [avg, he, iid, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ a => p a * mark (F a))]
  simp

lemma block_thin (I : Type) [Fintype I] [DecidableEq I] (hj : 0 < j) :
    Thin (block I hj) (1 / 32) (err j) := by
  intro V _ _ v hv z
  rw [block_avg hj v (fun x => mark (‖z + x‖ ^ 2 ≤ 1 / 32 * energy v))]
  let bad := fun ω => ‖signedSum v univ ω‖ ^ 2 < energy v / 4
  have hs := law_iid (I := I) law_fair
  calc
    _ ≤ avg (iid (iid fair)) (fun ω : Fin j → I → Bool =>
        mark (∀ r, bad (ω r)) + 1 / j) := by
      apply avg_mono (law_iid hs)
      intro ω
      by_cases h : ∀ r, bad (ω r)
      · rw [mark_true h]
        exact (avg_mark_le_one (law_iid (law_uniform hj)) _).trans
          (le_add_of_nonneg_right (by positivity))
      rw [mark_false h, zero_add]
      obtain ⟨r, hr⟩ := not_forall.mp h
      exact grid_hit hj _ z r hv (le_of_not_gt hr)
    _ ≤ _ := by
      rw [avg_add, avg_const (law_iid hs), all_iid (iid fair) bad]
      exact add_le_add (pow_le_pow_left₀ (avg_nonneg hs (fun _ => mark_nonneg _))
        (sign_small v hv) j) le_rfl

end LogRank.TensorTest
