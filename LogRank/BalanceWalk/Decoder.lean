module
public import LogRank.BalanceWalk.Average

/-!
# Entropy lost by a shift

A decoder with small error makes the entropy of an ordinary walk nearly
unchanged by translation. Only the number of supported letters enters
the error estimate. We use a Gibbs comparison with the decoded law plus
a small amount of uniform mass on a set containing the support.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceWalk
open Entropy Entropy.Law Balance Finset Real
open scoped Classical

variable {M : Type} [Fintype M]

def support (θ : Law M) := univ.filter fun a => 0 < θ a

lemma mem_support (θ : Law M) (a : M) : a ∈ support θ ↔ 0 < θ a := by simp [support]

lemma support_nonempty (θ : Law M) : (support θ).Nonempty := by
  obtain ⟨x,hx⟩ := θ.exists_pos
  exact ⟨x,(mem_support θ x).mpr hx⟩

lemma support_one (θ : Law M) : 1 ≤ ((support θ).card:ℝ) :=
  Nat.one_le_cast.mpr (card_pos.mpr (support_nonempty θ))

lemma log_support (θ : Law M) : θ.H ≤ log ((support θ).card:ℝ) :=
  θ.H_le_log_card _ fun x hx => (mem_support θ x).mpr hx

lemma entropy_decoder (q : Law M) (f dec : M → M) {γ : ℝ} (hγ : 0 < γ) :
    q.H - (q.push f).H ≤ γ + (log ((support q).card:ℝ) - log γ) *
      q.prob (fun x => dec (f x) ≠ x) := by
  let S := support q
  let b (x : M) := (q.push f).push dec x + if x ∈ S then γ / S.card else 0
  have hs : 0 < (S.card:ℝ) := zero_lt_one.trans_le (support_one q)
  have ht (x : M) (hx : 0 < q x) : γ / S.card ≤ b x := by
    unfold b
    rw [ite_eq_left (show x ∈ S from (mem_support q x).mpr hx)]
    exact le_add_of_nonneg_left (Law.nn _ _)
  have hn (x : M) : 0 ≤ b x := add_nonneg (Law.nn _ _) (by split <;> positivity)
  have hp (x : M) (hx : 0 < q x) := (div_pos hγ hs).trans_le (ht x hx)
  have he : ∑ x, b x = 1 + γ := by
    unfold b
    rw [sum_add_distrib,Law.total,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hs.ne']
  have hg := q.gibbs b hn hp
  rw [he,E_sub,E_log] at hg
  let A := log (S.card:ℝ) - log γ
  have hd : q.E (fun x => log (q.push f (f x)) - log (b x)) ≤
      A * q.prob (fun x => dec (f x) ≠ x) := by
    rw [prob_E,← E_mul_left]
    refine q.E_mono fun x hx => ?_
    split
    · rw [mul_one]
      have hh := log_le_log (div_pos hγ hs) (ht x hx)
      rw [log_div hγ.ne' hs.ne'] at hh
      unfold A
      linarith only [hh,log_nonpos ((q.push f).nn (f x)) ((q.push f).le_one (f x))]
    next ht' =>
      rw [mul_zero,sub_nonpos]
      have hh := (q.push f).le_push dec (f x)
      rw [not_not.mp ht'] at hh
      exact log_le_log (hx.trans_le (q.le_push f x))
        (hh.trans (le_add_of_nonneg_right (by split <;> positivity)))
  rw [E_sub,← E_push q f (fun y => log (q.push f y)),E_log] at hd
  change _ ≤ γ + A * _
  linarith only [hg,hd]

variable [AddCommMonoid M] (θ : Law M)

lemma walk_card (t : ℕ) :
    (support (MonoidHeat.walk θ t)).card ≤ (support θ).card ^ t := by
  let S := support θ
  let F (x : Fin t → S) := ∑ i, (x i).val
  have hs : support (MonoidHeat.walk θ t) ⊆ univ.image F := by
    intro y hy
    have hy' := (mem_support _ _).mp hy
    have h : (θ.samples (Fin t)).push (fun x => ∑ i, x i) = MonoidHeat.walk θ t := by
      simpa using MonoidHeat.push_samples_sum θ (Fin t)
    rw [← h,push_pos_iff] at hy'
    obtain ⟨x,hx,rfl⟩ := hy'
    have hp (i : Fin t) : x i ∈ S :=
      (mem_support _ _).mpr (tensor_pos (fun _ => θ) hx i)
    exact mem_image.mpr ⟨fun i => ⟨x i,hp i⟩,mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp [S]))

lemma walk_log_card (t : ℕ) :
    log ((support (MonoidHeat.walk θ t)).card:ℝ) ≤ t * log ((support θ).card:ℝ) := by
  have ht : ((support (MonoidHeat.walk θ t)).card:ℝ) ≤ ((support θ).card:ℝ)^t :=
    by exact_mod_cast walk_card θ t
  exact (log_le_log (zero_lt_one.trans_le (support_one _)) ht).trans_eq (log_pow _ _)

lemma decoder_bound {K γ : ℝ} (hd : MonoidRows.Decoder θ K)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (t : ℕ) (ht : (t:ℝ) ≤ K^2) :
    θ.E (erased θ t) ≤ γ + (t * log ((support θ).card:ℝ) - log γ) * K ^ (-(8:ℝ)) := by
  obtain ⟨dec,he⟩ := hd t ht
  let w := MonoidHeat.walk θ t
  let A := log ((support w).card:ℝ) - log γ
  have ha : 0 ≤ A := sub_nonneg.mpr
    ((log_nonpos hγ.le hγ').trans (log_nonneg (support_one _)))
  have hb : A ≤ t * log ((support θ).card:ℝ) - log γ := sub_le_sub (walk_log_card θ t) le_rfl
  have hh : θ.E (erased θ t) ≤ θ.E (fun a =>
      γ + A * w.prob (fun q => dec a (a+q) ≠ q)) :=
    θ.E_mono fun a _ => entropy_decoder w (a + ·) (dec a) hγ
  rw [E_add,E_const,E_mul_left] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  exact mul_le_mul hb he (θ.E_nonneg fun _ => prob_nn _ _) (ha.trans hb)

end LogRank.BalanceWalk
