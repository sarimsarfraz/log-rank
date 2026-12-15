module
public import LogRank.MonoidRows.Duplication
public import LogRank.MarkedRows.Tight

/-! A single complementary-sum decoder works at every output position. -/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Heat Entropy Entropy.Law Finset Real MonoidRows
open Stretched (prob_or prob_union_le prob_mono_on prob_push)
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D n : ℕ} {Good : G → Prop} {dec : G → G → G}

lemma extended_size (h : Scale d D n K L) : ((n+1:ℕ):ℝ) ≤ K^3 := by
  have hu : 2 ≤ K := by linarith only [log_le_sub_one_of_pos h.Kpos,h.logK]
  rw [Nat.cast_add,Nat.cast_one]
  exact (show (n:ℝ)+1 ≤ K^2 by nlinarith only [hu,h.nK]).trans
    (pow_le_pow_right₀ h.hk (by decide))

lemma rare_cost (h : Scale d D n K L) (hg : RareBad η K Good) (m : ℕ) (hm : (m:ℝ) ≤ K^3) :
    (MonoidHeat.walk η m).prob (fun w => ¬ Good w) ≤ K ^ (-(8:ℝ)) := by
  refine (hg m hm).trans ?_
  rw [rpow_neg (zero_le_one.trans h.hk),show (8:ℝ) = (↑(8:ℕ):ℝ) by norm_num,rpow_natCast]
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos h.Kpos 8)
    (pow_le_pow_right₀ h.hk (show 8 ≤ 400 by decide))

theorem extended_bad (h : Scale d D (Fintype.card I) K L) (hg : RareBad η K Good)
    (i j : I) (B : ℝ) :
    B * (twins η i j).prob (fun w => B ≤ weakMass η i j w.1 ∧
      ¬ Good (w.1.2 j + (rest w.1.2 j + w.2.1 i))) ≤ K ^ (-(8:ℝ)) := by
  refine (twins_sum_dom η i j B (fun a v => ¬ Good (a+v))).trans ?_
  rw [← walk_prob η (Fintype.card I) (fun w => ¬ Good w)]
  exact rare_cost h hg _ (extended_size h)

theorem local_error (h : Scale d D (Fintype.card I) K L)
    (hdec : Decoder η K) (hg : RareBad η K Good) (i j : I) :
    (draw η I).prob (fun t => i ∉ J η K t.1 (t.2 j) ∧
      ¬ Local Good i t.1 (t.2 j) (rest t.2 j)) ≤ 3 * K ^ (-(7:ℝ)) := by
  let B := K ^ (-(1/50:ℝ))
  have hB : 0 < B := rpow_pos_of_pos h.Kpos _
  let E (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧ mismatch i j w
  let R (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧
    ¬ Good (w.1.2 j + (rest w.1.2 j + w.2.1 i))
  have hu : B * (twins η i j).prob (fun w => E w ∨ R w) ≤ 3 * K ^ (-(8:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (prob_or _ _ _) hB.le).trans ?_
    rw [mul_add]
    exact (add_le_add (Retune.cancel_error η i j h hdec hB.le) (extended_bad h hg i j B)).trans_eq
      (by ring)
  rw [← twins_first η i j]
  apply le_of_mul_le_mul_left _ hB
  refine (mul_le_mul_of_nonneg_left (prob_mono_on _ ?_) hB.le).trans (hu.trans ?_)
  · rintro ⟨t,s⟩ hts ⟨hw,hn⟩
    have hw' : B ≤ weakMass η i j t := (weakMass_iff η i j).mpr hw
    by_cases he : mismatch i j (t,s)
    · exact Or.inl ⟨hw',he⟩
    obtain ⟨ht,hs,hr,ha⟩ := twins_pos η i j hts
    refine Or.inr ⟨hw',fun hgood => hn ?_⟩
    refine ⟨s.1 i,rest s.2 j,?_,not_not.mp he,?_⟩
    · rw [← hr,← ha]
      exact sum_match η i j hs
    rw [(coupling η I).same t ht,← add_rest t.2 j,add_assoc]
    exact hgood
  unfold B
  rw [mul_left_comm,← rpow_add h.Kpos]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.hk (by norm_num)) (by norm_num)

lemma support_price (h : Scale d D n K L) :
    K ^ (-(8:ℝ)) + (K ^ (-(8:ℝ)) + (n:ℝ) * (3 * K ^ (-(7:ℝ)))) ≤ K ^ (-(5:ℝ)) := by
  have hu : 5 ≤ K := by linarith only [log_le_sub_one_of_pos h.Kpos,h.logK]
  have he : (n:ℝ) * (3 * K ^ (-(7:ℝ))) ≤ 3 * K ^ (-(6:ℝ)) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h.nK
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
    exact rare_cost h hg _ (h.nK.trans (le_self_pow₀ h.hk (by decide)))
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
  obtain ⟨dec,hd⟩ := hdec _ ((Nat.cast_le.mpr (Nat.sub_le (Fintype.card I) 1)).trans
    (h.nK.trans (le_self_pow₀ h.hk (by decide : 2 ≠ 0))))
  exact ⟨dec,fun j => usable_bound h hdec hg j hd⟩

end LogRank.MarkedRows

