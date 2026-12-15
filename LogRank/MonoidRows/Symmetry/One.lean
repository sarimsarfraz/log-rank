module
public import LogRank.MonoidRows.Symmetry.Compare

/-! One direction of symmetry by resampling one weak input. -/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Symmetry
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

def fail (η : Law G) (K : ℝ) (i j : I) (u : Pair I G) : Prop :=
  i ∉ J η K u.1 (u.2 j) ∧ j ∈ J η K u.2 (u.1 i)

lemma one_side (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (hdec : Decoder η K) (i j : I) :
    (draw η I).prob (fail η K i j) ≤ exp (-L/3) := by
  let μ := twins η i j
  let n := Fintype.card I
  let B := exp (-L)
  let δ := exp (-L/2)
  let X (x : I → G) := p η n (∑ k, x k) (x i) < B
  let T (k : I) (x : I → G) := ¬ Tight η n (x k) (rest x k)
  let A (w : Pair I G × Pair I G) := i ∉ J η K w.1.1 (w.1.2 j) ∧ weakMass η i j w.1 < B
  let C (w : Pair I G × Pair I G) := X w.1.1
  let D₁ (w : Pair I G × Pair I G) := T i w.1.1
  let D₂ (w : Pair I G × Pair I G) := T j w.2.2
  let E (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧ mismatch i j w
  let W (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧
    ¬ Tight η n (w.2.1 i) (rest w.1.2 j)
  let Z (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧
    p η n (rest w.1.2 j + w.2.1 i) (w.2.1 i) < exp (-(10*L))
  let R (w : Pair I G × Pair I G) := comparison η i j K L w.1 (w.2.1 i)
  have hp : 2 * K ^ (-(8:ℝ)) ≤ 2 * exp (-(10*L)/2) :=
    mul_le_mul_of_nonneg_left ((tiny h).trans (exp_le_exp.mpr (by linarith only [h.L1])))
      (by norm_num)
  have hp' : 2 * K ^ (-(8:ℝ)) ≤ δ :=
    hp.trans (absorb_exp (by linarith only [h.L1]))
  have ha : μ.prob A ≤ 2*δ := by
    rw [show μ.prob A = (draw η I).prob (fun u =>
      i ∉ J η K u.1 (u.2 j) ∧ weakMass η i j u < B) from twins_first η i j
      (fun u => i ∉ J η K u.1 (u.2 j) ∧ weakMass η i j u < B)]
    exact tail_F h hs hb i j
  have hc : μ.prob C ≤ 2*δ := by
    rw [show μ.prob C = (draw η I).prob (fun u => X u.1) from twins_first η i j (fun u => X u.1),
      ← prob_push (draw η I) Prod.fst X,(coupling η I).left]
    exact tail_p h hs hb i le_rfl (by linarith only [h.L1])
  have hd₁ : μ.prob D₁ ≤ δ := by
    rw [show μ.prob D₁ = (draw η I).prob (fun u => T i u.1) from twins_first η i j (fun u => T i u.1),
      ← prob_push (draw η I) Prod.fst (T i),(coupling η I).left]
    exact (tight_original η h hdec i).trans hp'
  have hd₂ : μ.prob D₂ ≤ δ := by
    rw [show μ.prob D₂ = (draw η I).prob (fun u => T j u.2) from twins_second η i j (fun u => T j u.2),
      ← prob_push (draw η I) Prod.snd (T j),(coupling η I).right]
    exact (tight_original η h hdec j).trans hp'
  have he : μ.prob E ≤ δ :=
    remove_price h ((cancel_error η i j h hdec (exp_pos _).le).trans hp)
  have hw : μ.prob W ≤ δ :=
    remove_price h ((tight_fresh η h hdec i j B).trans hp)
  have hz : μ.prob Z ≤ δ := remove_price h (fresh_tail h hs hb i j B)
  have hr : μ.prob R ≤ δ := comparison_prob η i j h
  have hi : μ.prob (fun w => A w ∨ C w ∨ D₁ w ∨ D₂ w ∨ E w ∨ W w ∨ Z w ∨ R w)
      ≤ 2*δ + (2*δ + (δ + (δ + (δ + (δ + (δ + δ)))))) := by
    refine (prob_or μ A _).trans (add_le_add ha ?_)
    refine (prob_or μ C _).trans (add_le_add hc ?_)
    refine (prob_or μ D₁ _).trans (add_le_add hd₁ ?_)
    refine (prob_or μ D₂ _).trans (add_le_add hd₂ ?_)
    refine (prob_or μ E _).trans (add_le_add he ?_)
    refine (prob_or μ W _).trans (add_le_add hw ?_)
    exact (prob_or μ Z R).trans (add_le_add hz hr)
  rw [← twins_first η i j]
  refine (prob_mono_on μ ?_).trans (hi.trans ?_)
  · rintro ⟨t,s⟩ ht hfail
    by_cases hA : weakMass η i j t < B
    · exact Or.inl ⟨hfail.1,hA⟩
    refine Or.inr (or_iff_not_imp_left.mpr fun hC =>
      or_iff_not_imp_left.mpr fun hD₁ => or_iff_not_imp_left.mpr fun hD₂ =>
      or_iff_not_imp_left.mpr fun hE => or_iff_not_imp_left.mpr fun hW =>
      or_iff_not_imp_left.mpr fun hZ => ?_)
    have hB := le_of_not_gt hA
    refine ⟨hB,(mem_filter.mp hfail.2).2,?_⟩
    exact transfer η ht (le_of_not_gt hC) (le_of_not_gt fun h => hZ ⟨hB,h⟩)
      (not_not.mp hD₁) (not_not.mp fun h => hW ⟨hB,h⟩) (not_not.mp hD₂)
      (fun h => hE ⟨hB,h⟩)
  have hcost : 10 * exp (-L/2) ≤ exp (-L/3) := absorb_exp (by linarith only [h.L1])
  linarith only [hcost]

end LogRank.MonoidRows.Symmetry
