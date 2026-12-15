module
public import LogRank.MonoidRows.Candidates
public import LogRank.MonoidRows.Twins.Cancel

/-!
# Posterior mass of the actual complementary sum

If a deterministic decoder succeeds with error δ, the actual
complement carries at least half of the conditional mass except
on an event of probability at most 2δ.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  (η : Law G) {d D n : ℕ} {K L : ℝ}

def Tight (n : ℕ) (a v : G) : Prop :=
  (MonoidHeat.walk η (n-1)).prob (fun w => a+w = a+v) ≤ 2 * MonoidHeat.walk η (n-1) v

private theorem fiber_bound (ν : Law G) (a q : G) (dec : G → G) :
    ν.prob (fun v => a+v = q ∧
        ¬ (ν.prob (fun w => a+w = a+v) ≤ 2 * ν v)) ≤
      2 * ν.prob (fun v => a+v = q ∧ dec (a+v) ≠ v) := by
  let E := fun v => a+v = q
  let F := fun v => a+v = q ∧ dec (a+v) ≠ v
  have hm : ν.prob E ≤ ν (dec q) + ν.prob F := by
    have he : ν.prob (fun v => v = dec q) = ν (dec q) := by simp [prob]
    rw [← he]
    refine (ν.prob_mono ?_).trans (prob_or ν _ F)
    intro v hv
    by_cases hx : dec (a+v) = v
    · exact Or.inl (hx.symm.trans (congrArg dec hv))
    exact Or.inr ⟨hv,hx⟩
  by_cases h : 2*ν (dec q) < ν.prob E
  · refine (ν.prob_mono fun _ h => h.1).trans ?_
    change ν.prob E ≤ 2 * ν.prob F
    linarith only [hm,h]
  refine (ν.prob_mono (Q := F) ?_).trans (by linarith only [ν.prob_nn F])
  rintro v ⟨hv,hl⟩
  refine ⟨hv,fun he => h ?_⟩
  unfold E
  rw [← hv]
  simpa only [he] using (lt_of_not_ge hl)

theorem tight_error (h : Scale d D n K L) (hdec : Decoder η K) :
    η.E (fun a => (MonoidHeat.walk η (n-1)).prob (fun v => ¬ Tight η n a v)) ≤
      2 * K ^ (-(8:ℝ)) := by
  obtain ⟨dec,hd⟩ := hdec _ (decoder_rest_size h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
  rw [← E_mul_left]
  refine η.E_mono fun a _ => ?_
  let ν := MonoidHeat.walk η (n-1)
  have ht := sum_le_sum (s := univ) fun q _ => fiber_bound ν a q (dec a)
  rw [← mul_sum,partition_prob ν (fun v => a+v) univ
    (fun _ v => ¬ (ν.prob (fun w => a+w = a+v) ≤ 2*ν v)),
    partition_prob ν (fun v => a+v) univ (fun _ v => dec a (a+v) ≠ v)] at ht
  simpa only [mem_univ,true_and,Tight,ν] using ht

theorem tight_original (h : Scale d D (Fintype.card I) K L) (hdec : Decoder η K) (i : I) :
    (η.samples I).prob (fun x => ¬ Tight η (Fintype.card I) (x i) (rest x i)) ≤
      2 * K ^ (-(8:ℝ)) := by
  rw [prob_E]
  refine (E_one_rest η i (fun a v => mark (¬ Tight η (Fintype.card I) a v) 1)).trans_le ?_
  simpa only [prob_E,mark] using tight_error η h hdec

theorem tight_fresh (h : Scale d D (Fintype.card I) K L) (hdec : Decoder η K)
    (i j : I) (B : ℝ) :
    B * (twins η i j).prob (fun w => B ≤ weakMass η i j w.1 ∧
      ¬ Tight η (Fintype.card I) (w.2.1 i) (rest w.1.2 j)) ≤ 2 * K ^ (-(8:ℝ)) := by
  refine (twins_pair_dom η i j B
    (fun _ v z => ¬ Tight η (Fintype.card I) z v)).trans ?_
  rw [E_const]
  simp only [prob_E]
  rw [E_comm]
  simpa only [prob_E] using tight_error η h hdec

end LogRank.MonoidRows
