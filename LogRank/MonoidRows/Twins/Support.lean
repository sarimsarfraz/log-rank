module
public import LogRank.MonoidRows.Twins.Cancel

/-!
# Witnesses for support on the strong input positions

Every weak position gets its own duplicate. The resulting existential
witnesses can be intersected on the original space by a union bound,
without any mutual independence requirement.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D n : ℕ} {Good : G → Prop}

def RareBad (η : Law G) (K : ℝ) (Good : G → Prop) : Prop :=
  ∀ m : ℕ, (m:ℝ) ≤ K^3 → (MonoidHeat.walk η m).prob (fun w => ¬ Good w) ≤ (K^400)⁻¹

lemma RareBad.cost (h : Scale d D n K L) (hg : RareBad η K Good) (m : ℕ) (hm : (m:ℝ) ≤ K^3) :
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
  exact RareBad.cost h hg _ (extended_size h)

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
    exact (add_le_add (cancel_error η i j h hdec hB.le) (extended_bad h hg i j B)).trans_eq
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

end LogRank.MonoidRows
