module
public import LogRank.MarkedRows.Exchangeability
public import LogRank.MarkedRows.Record

/-!
# The selected pair in the marked experiment

The number of positive-probability records depends on the support of
the letter law. The ambient monoid can be arbitrarily larger.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat MonoidRows Finset Real
open Stretched (small)
open scoped Classical

variable {A I : Type} [Fintype A] [AddCommMonoid A] [Fintype I] [DecidableEq I]
  {η : Law A} {d D n : ℕ} {K L : ℝ}

private lemma options_card {T : Type} [DecidableEq T] (s : Finset T) (D : ℕ) (hs : 1 ≤ s.card) :
    ((range (D+1)).biUnion fun k => powersetCard k s).card ≤ (D+1) * s.card^D := by
  refine card_biUnion_le.trans ?_
  rw [← card_range (D+1),← smul_eq_mul,← sum_const]
  simp only [card_range,card_powersetCard]
  exact sum_le_sum fun k hk => (Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_right hs (Nat.le_of_lt_succ (mem_range.mp hk)))

lemma record_entropy (η : Law A) (K : ℝ) (D : ℕ) (j : I)
    (S : Finset A) (hs : ∀ a, 0 < η a → a ∈ S) :
    ((draw η I).push (fun t => record η K D t j)).H ≤
       log (S.card:ℝ) + log ((D:ℝ)+1) +
       D * (log (Fintype.card I:ℝ) + log (S.card:ℝ)) := by
  let μ := draw η I
  let W := μ.push (fun t => record η K D t j)
  let V := (univ : Finset I) ×ˢ S
  let T := S ×ˢ ((range (D+1)).biUnion fun k => powersetCard k V)
  have hw (w : Record I A) (h : 0 < W w) : w ∈ T := by
    obtain ⟨t,ht,rfl⟩ := (push_pos_iff _ _ _).mp h
    have hx : 0 < η.samples I t.1 := by
      rw [← (coupling η I).left]
      exact ht.trans_le (μ.le_push Prod.fst t)
    have hy : 0 < η.samples I t.2 := by
      rw [← (coupling η I).right]
      exact ht.trans_le (μ.le_push Prod.snd t)
    refine mem_product.mpr ⟨hs _ (tensor_pos (fun _ : I => η) hy j),?_⟩
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (record_card η K D t j)),
      mem_powersetCard.mpr ⟨?_,rfl⟩⟩
    intro z hz
    have he := (mem_graph.mp (marks_subset _ _ _ hz)).2
    exact mem_product.mpr ⟨mem_univ _,he.symm ▸ hs _ (tensor_pos (fun _ : I => η) hx z.1)⟩
  obtain ⟨a,ha⟩ := η.exists_pos
  have hs0 : 0 < S.card := card_pos.mpr ⟨a,hs _ ha⟩
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  have hv : 1 ≤ V.card := by rw [card_product,card_univ]; exact Nat.mul_pos hn hs0
  have hc : T.card ≤ S.card * ((D+1)*(Fintype.card I*S.card)^D) := by
    rw [card_product]
    apply Nat.mul_le_mul_left
    simpa only [V,card_product,card_univ] using options_card V D hv
  obtain ⟨w,h⟩ := W.exists_pos
  have ht : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨w,hw _ h⟩)
  refine (W.H_le_log_card T hw).trans ((log_le_log ht (Nat.cast_le.mpr hc)).trans_eq ?_)
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),add_assoc]

lemma Scale.poly_price (h : Scale d D n K L) : 10^22 * (D:ℝ)^5 ≤ exp (D:ℝ) := by
  have hd := zero_lt_one.trans_le h.D1
  have h₁ := log_le_sub_one_of_pos (by positivity : 0 < (D:ℝ)/10)
  rw [log_div hd.ne' (by norm_num)] at h₁
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [h₁,h.large,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem record_bound (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hu : log K ≤ 10^20*(D:ℝ)^3) (j : I) :
    ((draw η I).push (fun t => record η K D t j)).H ≤ exp (D:ℝ) := by
  let S := univ.filter fun a => 0 < η a
  obtain ⟨a,ha⟩ := η.exists_pos
  have hp : 0 < (S.card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
  have hx : log (S.card:ℝ) ≤ 10^20*(D:ℝ)^4 := by
    have hl := log_le_log hp hs
    rw [log_pow] at hl
    have he : (d:ℝ) ≤ D := by linarith only [h.dD,h.d1]
    linarith only [hl,mul_le_mul he hu (log_nonneg h.hk) (Nat.cast_nonneg _)]
  refine (record_entropy η K D j S (fun _ ha => mem_filter.mpr ⟨mem_univ _,ha⟩)).trans
    (le_trans ?_ h.poly_price)
  have hm := mul_le_mul_of_nonneg_left (add_le_add h.logn hx) (Nat.cast_nonneg D)
  have h₅ : (D:ℝ)^4 ≤ (D:ℝ)^5 := by
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right h.D4 (Nat.cast_nonneg D : (0:ℝ) ≤ D)
  linarith only [hx,hm,h.D1,h.D2,h.D3,h.D4,h₅,
    log_le_sub_one_of_pos (by positivity : 0 < (D:ℝ)+1)]

theorem balanced_records (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hu : log K ≤ 10^20*(D:ℝ)^3) :
    ∃ s j k, Balanced (draw η I) (record η K D) Prod.fst η D L s j k :=
  exchangeability h (record_exchangeable η K D I) (record_iid η K D I) (record_bound h hs hu)

end LogRank.MarkedRows
