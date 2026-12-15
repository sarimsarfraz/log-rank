module
public import LogRank.MonoidRows.Tail

/-!
# A scale with small conditional dependence

Use the clipped estimate on the regular event for a row of length
2N. The ordinary entropy of one label conditional on the total costs
at most 10000 D⁴, enough for a gap of exp(−40 D²) at some length
between N and 2N.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G : Type} [Fintype G] [AddCommMonoid G]
  {η : Law G} {K L : ℝ} {d D n : ℕ}

theorem irregular_price (h : Scale d D n K L) :
    2*(n:ℝ) * K ^ (-(d:ℝ)) * (log K/10) ≤ 1 := by
  have he : 2*(n:ℝ) * K ^ (-(d:ℝ)) ≤ exp (-(log K/2)) := by
    rw [rpow_def_of_pos h.Kpos,← log_le_iff_le_exp (by have := h.npos; positivity),
      log_mul (by have := h.npos; positivity) (exp_pos _).ne',log_exp]
    have hm := mul_le_mul_of_nonneg_left h.d1 (log_nonneg h.hk)
    linarith only [hm,h.two_n,h.D3,h.hL,h.KL,h.L1]
  refine (mul_le_mul_of_nonneg_right he (div_nonneg (log_nonneg h.hk) (by norm_num))).trans ?_
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  linarith only [add_one_le_exp (log K/2),h.logK]

theorem loss_bound (h : Scale d D n K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) : loss η n ≤ 10000 * (D:ℝ)^4 := by
  let I := Fin n
  let μ := η.samples I
  let i : I := ⟨0,by have := h.n_two; omega⟩
  let R := good η K d (id : (I → G) → I → G) id
  let q (x : I → G) := ∑ i, x i
  let Z (x : I → G) := x i
  have hm : μ.push id = η.samples I := by
    apply ext_E
    intro f
    rw [E_push]
    rfl
  have hc : MonoidHeat.Coupling η μ id id := ⟨hm,hm,fun _ _ => rfl⟩
  have hi : μ.prob (fun x => ¬ R x) ≤ 2 * (n:ℝ) * K ^ (-(d:ℝ)) := by
    simpa only [I,Fintype.card_fin,R,good] using irregular_bound hc h.hk hs
  have hlo : K ^ (-(1/100:ℝ)) ≤ μ.prob R := by
    have hu : exp (-10*L) ≤ 1/2 := by
      rw [show -10*L = -(10*L) by ring,exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by
        linarith only [h.L1,add_one_le_exp (10*L)])
    rw [prob_not] at hi
    linarith only [hi,h.irregular,hu,h.threshold]
  have hp := (rpow_pos_of_pos h.Kpos _).trans_le hlo
  have hsize : 10000 * (Fintype.card I:ℝ)^2 * d ≤ K ^ (1/20:ℝ) := by
    rw [Fintype.card_fin]
    exact h.size
  have hc' : truncH (μ.condition R) q Z (log K/10) ≤ L/16 := by
    have hu := (hb _ I μ id id R univ i hc hsize hlo
      (fun _ _ hx => hx) (fun _ _ _ j hj => (hj (mem_univ _)).elim)).1
    rw [Fintype.card_fin] at hu
    exact hu.trans h.budget
  have ht : truncH μ q Z (log K/10) ≤ L/16 + 2 := by
    refine (restore_truncH μ q Z R hp _).trans ?_
    have hu := mul_le_mul (μ.prob_le_one R) hc'
      (show 0 ≤ truncH (μ.condition R) q Z (log K / 10) from
        Law.E_nonneg _ fun x => le_min (surprise_nn _ _ _ x)
          (div_nonneg (log_nonneg h.hk) (by norm_num))) zero_le_one
    have hv := (mul_le_mul_of_nonneg_right hi
      (div_nonneg (log_nonneg h.hk) (by norm_num : (0:ℝ) ≤ 10))).trans (irregular_price h)
    linarith only [hu,hv]
  have hs' : ((univ.filter fun a => 0 < η a).card:ℝ) ≤ exp (10*(d:ℝ)*(log K/10)) := by
    rw [show 10*(d:ℝ)*(log K/10) = log K * d by ring,← rpow_def_of_pos h.Kpos,rpow_natCast]
    exact hs
  have hz (x) (hx : 0 < μ x) : Z x ∈ univ.filter fun a => 0 < η a :=
    mem_filter.mpr ⟨mem_univ _,tensor_pos (fun _ : I => η) hx i⟩
  have hg := condH_le_truncH μ q Z (by linarith only [h.d1] : 1 ≤ 10 * (d:ℝ)) hz hs'
  have he : condH μ q Z = loss η n := by
    simpa only [I,Fintype.card_fin] using condH_total η i
  rw [he] at hg
  have hw := mul_le_mul_of_nonneg_left ht (show 0 ≤ 10*(d:ℝ) by positivity)
  have h₁ := congrArg (fun z : ℝ => (d:ℝ)*z) h.hL
  have h₂ := congrArg (fun z : ℝ => z*(D:ℝ)^3) h.dD
  linarith only [hg,hw,h₁,h₂,h.dD,h.D1,h.D2,h.D3,h.D4]

private theorem gap_power {T : ℝ} (h : 1 ≤ T) :
    4 * (10000 * T^4) ≤ exp (20 * T^2) := by
  have ht := zero_lt_one.trans_le h
  calc
    _ ≤ 2^16 * T^4 := by rw [← mul_assoc]; gcongr; norm_num
    _ ≤ _ := by
      rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow]
      push_cast
      nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),log_le_sub_one_of_pos ht]

theorem select_scale (hd : 1 ≤ d) (hD : D = 10^9 * d)
    (hk : 1 ≤ K) (hK : 10^15 * (D:ℝ)^3 ≤ log K)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d) :
    ∃ n : ℕ, Scale d D n K (10^4 * (D:ℝ)^3) ∧
      (MonoidHeat.walk η n).E (gap η n) ≤ exp (-40*(D:ℝ)^2) := by
  let N := ⌈exp (100 * (D:ℝ)^2)⌉₊
  have hD' : (1:ℝ) ≤ D := Nat.one_le_cast.mpr
    (hd.trans (by rw [hD]; exact Nat.le_mul_of_pos_left _ (by norm_num)))
  have hn : exp (100 * (D:ℝ)^2) ≤ N := Nat.le_ceil _
  have he : 1 ≤ exp (100 * (D:ℝ)^2) := one_le_exp (by positivity)
  have hN : 1 ≤ N := Nat.one_le_cast.mp (he.trans hn)
  have hn' : (N:ℝ) ≤ 2 * exp (100 * (D:ℝ)^2) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
  have hm : (↑(2*N):ℝ) ≤ exp (110*(D:ℝ)^2) := by
    push_cast
    exact (show 2 * (N:ℝ) ≤ 4 * exp (100*(D:ℝ)^2) by linarith).trans
      (absorb_exp (by nlinarith only [hD']))
  have hscale : Scale d D (2*N) K (10^4 * (D:ℝ)^3) :=
    ⟨hd,hD,rfl,hK,hk,hn.trans (Nat.cast_le.mpr (by omega)),hm⟩
  have hprice : 4 * loss η (2*N) ≤ (N:ℝ) * exp (-40*(D:ℝ)^2)^2 := by
    refine (mul_le_mul_of_nonneg_left (loss_bound hscale hs (short_to_weak hb))
      (by norm_num : (0:ℝ) ≤ 4)).trans ((gap_power hD').trans ?_)
    calc
      _ = exp (100*(D:ℝ)^2) * exp (-40*(D:ℝ)^2)^2 := by
        rw [sq (exp _),← exp_add,← exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  obtain ⟨n,h₁,h₂,hg⟩ := exists_mean_gap η hN (exp_pos _).le hprice
  exact ⟨n,⟨hd,hD,rfl,hK,hk,hn.trans (Nat.cast_le.mpr h₁),(Nat.cast_le.mpr h₂).trans hm⟩,hg⟩

end LogRank.MonoidRows
