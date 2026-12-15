module
public import LogRank.MonoidRows.Twins.Domination

/-!
# Cancel the common output label after duplication

The original and duplicate complementary totals become equal after
adjoining the opposite input and the common output. Decode away the
output on both sides, paying twice the prescribed error in the
dominated measure.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  (η : Law G) (i j : I) {K L : ℝ} {d D n : ℕ}

theorem sum_match {t : Pair I G} (ht : 0 < draw η I t) :
    rest t.1 i + t.1 i = t.2 j + rest t.2 j := by
  rw [rest_add,add_rest]
  exact (coupling η I).same t ht

theorem extended_match {t s : Pair I G} (h : 0 < twins η i j (t,s)) :
    t.2 j + (rest t.2 j + s.1 i) = s.2 j + (rest s.2 j + t.1 i) := by
  obtain ⟨ht,hs,hr,_⟩ := twins_pos η i j h
  rw [← add_assoc,← add_assoc,← sum_match η i j ht,← sum_match η i j hs,hr,add_right_comm]

lemma n_le_K (h : Scale d D n K L) : (n:ℝ) ≤ K := by
  rw [← log_le_log_iff h.npos h.Kpos]
  linarith only [h.logn,h.hK,h.D3,sq_nonneg (D:ℝ)]

lemma decoder_size (h : Scale d D n K L) : (n:ℝ) ≤ K^2 :=
  (n_le_K h).trans (le_self_pow₀ h.hk (by decide))

lemma decoder_rest_size (h : Scale d D n K L) : ((n-1:ℕ):ℝ) ≤ K^2 :=
  (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (decoder_size h)

lemma extended_size (h : Scale d D n K L) : ((n+1:ℕ):ℝ) ≤ K^3 := by
  have hu : 2 ≤ K := by
    have hh := log_le_sub_one_of_pos h.Kpos
    linarith only [hh,h.logK]
  rw [Nat.cast_add,Nat.cast_one]
  exact (show (n:ℝ)+1 ≤ K^2 by nlinarith only [hu,n_le_K h]).trans
    (pow_le_pow_right₀ h.hk (by decide))

def mismatch (w : Pair I G × Pair I G) : Prop :=
  rest w.1.2 j + w.2.1 i ≠ rest w.2.2 j + w.1.1 i

theorem cancel_error (h : Scale d D (Fintype.card I) K L) (hdec : Decoder η K)
    {B : ℝ} (hB : 0 ≤ B) :
    B * (twins η i j).prob (fun w => B ≤ weakMass η i j w.1 ∧ mismatch i j w) ≤
      2 * K ^ (-(8:ℝ)) := by
  obtain ⟨dec,hd⟩ := hdec _ (decoder_size h)
  let P (a v : G) := dec a (a+v) ≠ v
  let Q (t s : Pair I G) := P (t.2 j) (rest t.2 j + s.1 i)
  let X (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧ Q w.1 w.2
  let Y (w : Pair I G × Pair I G) := B ≤ weakMass η i j w.1 ∧ Q w.2 w.1
  have hx : B * (twins η i j).prob X ≤ K ^ (-(8:ℝ)) :=
    (twins_sum_dom η i j B P).trans hd
  have hy : B * (twins η i j).prob Y ≤ K ^ (-(8:ℝ)) :=
    (twins_swap_dom η i j B P).trans hd
  rw [two_mul]
  refine le_trans ?_ (add_le_add hx hy)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (prob_or _ X Y)) hB
  refine prob_mono_on _ ?_
  rintro ⟨t,s⟩ ht ⟨hb,hne⟩
  by_cases hx : Q t s
  · exact Or.inl ⟨hb,hx⟩
  refine Or.inr ⟨hb,?_⟩
  intro hy
  apply hne
  have he := extended_match η i j ht
  have ha := (twins_pos η i j ht).2.2.2
  exact (not_not.mp hx).symm.trans ((congrArg₂ dec ha.symm he).trans hy)

end LogRank.MonoidRows
