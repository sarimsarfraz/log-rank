module
public import LogRank.MarkedRows.ListEntropy
public import LogRank.Fourier
public import LogRank.CheapBranch

/-!
# Conditional entropy of a letter given the sum

These estimates apply from a single letter up through the longest
length needed by the fixed point. Only the short entropy hypothesis
and the support size enter, without a decoder assumption.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat MonoidRows Finset Real
open Stretched (small prob_or prob_mono_on)
open scoped Classical

variable {A I : Type} [Fintype A] [AddCommMonoid A] [Fintype I] [DecidableEq I]
  {η : Law A} {d D n : ℕ} {K L : ℝ}

structure Length (d D n : ℕ) (K : ℝ) : Prop where
  hd : 1 ≤ d
  hD : D = 10^11 * d
  hK : 10^15 * (D:ℝ)^2 ≤ log K
  hk : 1 ≤ K
  hn : 1 ≤ n
  hu : (n:ℝ) ≤ exp (10^6*(D:ℝ))

namespace Length
variable (h : Length d D n K)
include h

lemma d1 : (1:ℝ) ≤ d := Nat.one_le_cast.mpr h.hd
lemma dD : (D:ℝ) = 10^11 * (d:ℝ) := by rw [h.hD]; push_cast; norm_num
lemma D1 : 1 ≤ (D:ℝ) := by linarith only [h.d1,h.dD]
lemma D2 : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith only [h.D1]
lemma Kpos : 0 < K := zero_lt_one.trans_le h.hk
lemma npos : (0:ℝ) < n := Nat.cast_pos.mpr h.hn
lemma logn : log (n:ℝ) ≤ 10^6 * D := (log_le_iff_le_exp h.npos).mpr h.hu

lemma size : 10000 * (n:ℝ)^2 * d ≤ K ^ (1/20:ℝ) := by
  have hd := zero_lt_one.trans_le h.d1
  have hn := h.npos
  rw [rpow_def_of_pos h.Kpos,← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) hd.ne',log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000),
    log_le_sub_one_of_pos hd,h.dD,h.D1,h.D2,h.logn,h.hK]

lemma irregular : 2*(n:ℝ)*K ^ (-(d:ℝ)) ≤ K ^ (-(1/100:ℝ)) := by
  have hn := h.npos
  rw [rpow_def_of_pos h.Kpos,rpow_def_of_pos h.Kpos,← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by norm_num) hn.ne']
  linarith only [h.logn,h.hK,h.D1,h.D2,mul_le_mul_of_nonneg_left h.d1 (log_nonneg h.hk),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma price : 5000 * (d:ℝ) * log (2*(n:ℝ)) ≤ (D:ℝ)^2 := by
  have hh : log (2*(n:ℝ)) ≤ 1000001 * (D:ℝ) := by
    rw [log_mul (by norm_num) h.npos.ne']
    linarith only [h.logn,h.D1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he := congrArg (fun x : ℝ => x*D) h.dD
  linarith only [he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d),sq_nonneg (D:ℝ)]

lemma miss_price : 2 * K ^ (-(1/100:ℝ)) * (d * log K) ≤ 1 := by
  have ha : 2*(d:ℝ) ≤ log K/40000 := by linarith only [h.hK,h.D2,h.dD,h.d1]
  have hn := log_nonneg h.hk
  have hs : 2 * (d * log K) ≤ exp (log K/200)^2 := by
    have he : log K / 200 ≤ exp (log K/200) := by linarith only [add_one_le_exp (log K/200)]
    exact le_trans (b := (log K/200)^2) (by linarith only [mul_le_mul_of_nonneg_right ha hn])
      (pow_le_pow_left₀ (by positivity) he _)
  rw [rpow_def_of_pos h.Kpos,mul_right_comm,show log K * (-(1/100:ℝ)) = -(log K/100) by ring,
    exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  rwa [sq,← exp_add,show log K/200 + log K/200 = log K/100 by ring] at hs

end Length

theorem total_list (h : Length d D (Fintype.card I) K)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d) (j : I) :
    ∃ book : A → Finset A, (∀ z, ((book z).card:ℝ) ≤ exp
      (10000 * d * log (2*(Fintype.card I:ℝ)))) ∧
      (η.samples I).prob (fun x => x j ∉ book (∑ i, x i)) ≤ 2*K ^ (-(1/100:ℝ)) := by
  let μ := η.samples I
  let E (x : I → A) := ∀ i, regular η K d (x i) ∧ regular η K d (x i)
  have hm : μ.push id = μ := by apply ext_E; intro f; rw [E_push]; rfl
  have hc : MonoidHeat.Coupling η μ id id := ⟨hm,hm,fun _ _ => rfl⟩
  let t := 5000 * d * log (2*(Fintype.card I:ℝ))
  have hlog := log_size_lower h.hn
  have ht : 1 ≤ t := by
    unfold t
    linarith only [h.d1,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)]
  have ht' : t ≤ log K/10 :=
    h.price.trans (by linarith only [h.hK,sq_nonneg (D:ℝ)])
  have hprice : 1000 * d * log (2 * (↑(max 1 (univ : Finset I).card):ℝ)) ≤ t/2 := by
    rw [card_univ,max_eq_right h.hn]
    unfold t at *
    linarith only [ht]
  obtain ⟨book,hc',he⟩ := (short_observations hb hc h.hk h.size E univ j
    (fun _ _ h => h) (fun _ _ _ i hi => (hi (mem_univ i)).elim) ht ht' hprice).1
  refine ⟨book,fun z => (hc' z).trans_eq (congrArg exp (by unfold t; ring)),?_⟩
  have hi : μ.prob (fun x => ¬E x) ≤ K ^ (-(1/100:ℝ)) :=
    (irregular_bound hc h.hk hs).trans h.irregular
  rw [two_mul]
  refine (μ.prob_mono ?_).trans ((prob_or _ _ _).trans (add_le_add he hi))
  exact fun x hx => if h : E x then Or.inl ⟨h,hx⟩ else Or.inr h

theorem loss_bound (hd : 1 ≤ d) (hD : D = 10^11*d) (hL : L = 10^4*(D:ℝ)^2)
    (hK : 10^15*(D:ℝ)^2 ≤ log K) (hk : 1 ≤ K)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d)
    {n : ℕ} (hn : 1 ≤ n) (hu : (n:ℝ) ≤ exp (10^6*(D:ℝ))) :
    loss η n ≤ L/8 := by
  have h : Length d D n K := ⟨hd,hD,hK,hk,hn,hu⟩
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨book,hc,he⟩ := total_list (by rw [Fintype.card_fin]; exact h) hs hb i
  rw [Fintype.card_fin] at hc
  let S := univ.filter fun a => 0 < η a
  have hs' : (S.card:ℝ) ≤ exp (d * log K) := by
    rw [exp_nat_mul,exp_log h.Kpos]
    exact hs
  have hp : 0 ≤ 10000 * d * log (2 * (n:ℝ)) :=
    mul_nonneg (by positivity) (by linarith only [log_size_lower hn])
  have hm := list_condH (η.samples (Fin n)) (fun x => ∑ j, x j) (fun x => x i) book S hp
    hc hs' (fun _ hx => mem_filter.mpr ⟨mem_univ _,tensor_pos (fun _ => η) hx i⟩)
  rw [condH_total,Fintype.card_fin] at hm
  have hw := (mul_le_mul_of_nonneg_right he
    (mul_nonneg (Nat.cast_nonneg d) (log_nonneg hk))).trans h.miss_price
  linarith only [hm,hw,h.price,hL,h.D1,h.D2]

end LogRank.MarkedRows
