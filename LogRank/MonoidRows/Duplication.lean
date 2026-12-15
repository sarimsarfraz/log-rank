module
public import LogRank.MonoidRows.Twins.Support

/-! A single complementary-sum decoder works at every output position. -/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D n : ℕ} {Good : G → Prop} {dec : G → G → G}

lemma support_price (h : Scale d D n K L) :
    K ^ (-(8:ℝ)) + (K ^ (-(8:ℝ)) + (n:ℝ) * (3 * K ^ (-(7:ℝ)))) ≤ K ^ (-(5:ℝ)) := by
  have hu : 5 ≤ K := by linarith only [log_le_sub_one_of_pos h.Kpos,h.logK]
  have he : (n:ℝ) * (3 * K ^ (-(7:ℝ))) ≤ 3 * K ^ (-(6:ℝ)) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (n_le_K h)
      (rpow_pos_of_pos h.Kpos _).le).trans_eq ?_) (by norm_num)
    nth_rw 1 [← rpow_one K]
    rw [← rpow_add h.Kpos]
    norm_num
  have hf : 5 * K ^ (-(6:ℝ)) ≤ K ^ (-(5:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hu (rpow_pos_of_pos h.Kpos _).le).trans_eq ?_
    nth_rw 1 [← rpow_one K]
    rw [← rpow_add h.Kpos]
    norm_num
  linarith only [he,hf,rpow_le_rpow_of_exponent_le h.hk (by norm_num : -(8:ℝ) ≤ -6)]

lemma actual_error (j : I)
    (hd : η.E (fun a => (MonoidHeat.walk η (Fintype.card I-1)).prob
      (fun w => dec a (a+w) ≠ w)) ≤ K ^ (-(8:ℝ))) :
    (draw η I).prob (fun t => dec (t.2 j) (∑ i, t.1 i) ≠ rest t.2 j) ≤ K ^ (-(8:ℝ)) := by
  let P (y : I → G) := dec (y j) (y j + rest y j) ≠ rest y j
  refine (prob_mono_on _ (Q := fun t => P t.2) ?_).trans ?_
  · intro t ht he
    unfold P
    rw [add_rest,← (coupling η I).same t ht]
    exact he
  rw [← prob_push (draw η I) Prod.snd P,(coupling η I).right,prob_E]
  refine (E_one_rest η j (fun a w => mark (dec a (a+w) ≠ w) 1)).trans_le ?_
  simpa only [prob_E,mark] using hd

theorem usable_bound (h : Scale d D (Fintype.card I) K L)
    (hdec : Decoder η K) (hg : RareBad η K Good) (j : I)
    (hd : η.E (fun a => (MonoidHeat.walk η (Fintype.card I-1)).prob
      (fun w => dec a (a+w) ≠ w)) ≤ K ^ (-(8:ℝ))) :
    (draw η I).prob (fun t => ¬ Usable η K Good dec j t) ≤ K ^ (-(5:ℝ)) := by
  let μ := draw η I
  let B (t : Pair I G) := ¬ Good (∑ i, t.1 i)
  let E (t : Pair I G) := dec (t.2 j) (∑ i, t.1 i) ≠ rest t.2 j
  let R (i : I) (t : Pair I G) := i ∉ J η K t.1 (t.2 j) ∧
    ¬ Local Good i t.1 (t.2 j) (rest t.2 j)
  have hb : μ.prob B ≤ K ^ (-(8:ℝ)) := by
    have he : μ.push (fun t => ∑ i, t.1 i) = MonoidHeat.walk η (Fintype.card I) := by
      rw [show (fun t : Pair I G => ∑ i, t.1 i) =
        (fun x : I → G => ∑ i, x i) ∘ Prod.fst from rfl,← push_comp,(coupling η I).left,
        MonoidHeat.push_samples_sum]
    rw [show μ.prob B = (μ.push (fun t => ∑ i, t.1 i)).prob (fun x => ¬ Good x) from
      (prob_push μ (fun t => ∑ i, t.1 i) (fun x => ¬ Good x)).symm,he]
    exact RareBad.cost h hg _ ((n_le_K h).trans (le_self_pow₀ h.hk (by decide)))
  have he : μ.prob E ≤ K ^ (-(8:ℝ)) := actual_error j hd
  have hr := prob_union_le μ univ R (fun i _ => local_error h hdec hg i j)
  rw [card_univ] at hr
  refine le_trans (μ.prob_mono ?_) (le_trans ((prob_or μ B _).trans
    (add_le_add hb ((prob_or μ E _).trans (add_le_add he hr)))) (support_price h))
  intro t ht
  unfold Usable at ht
  push Not at ht
  refine or_iff_not_imp_left.mpr fun hb => or_iff_not_imp_left.mpr fun he => ?_
  obtain ⟨i,hi,hn⟩ := ht (not_not.mp hb) (not_not.mp he)
  exact ⟨i,mem_univ _,hi,hn⟩

theorem exists_usable (h : Scale d D (Fintype.card I) K L)
    (hdec : Decoder η K) (hg : RareBad η K Good) :
    ∃ dec : G → G → G, ∀ j : I,
      (draw η I).prob (fun t => ¬ Usable η K Good dec j t) ≤ K ^ (-(5:ℝ)) := by
  obtain ⟨dec,hd⟩ := hdec _ (decoder_rest_size h)
  exact ⟨dec,fun j => usable_bound h hdec hg j hd⟩

end LogRank.MonoidRows
