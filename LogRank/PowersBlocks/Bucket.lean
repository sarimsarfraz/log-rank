module
public import LogRank.PowersBlocks.Parameters

/-!
# A finite set of spectral intervals for the second marginal

Every eigenvalue smaller than the reciprocal dimension goes into
the first interval. Its entire contribution to the entropy error
is at most one, including arbitrarily small positive eigenvalues.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law

abbrev Bucket (b : ℕ) := Fin (⌈log (b:ℝ)⌉₊+1)

def index (b : ℕ) (x : ℝ) : Bucket b :=
  ⟨min ⌈log (b*x)⌉₊ ⌈log (b:ℝ)⌉₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

def height {b : ℕ} (i : Bucket b) := exp (i.val:ℝ) / b

variable {b : ℕ} {x : ℝ}

lemma height_pos (hb : 0 < b) (i : Bucket b) : 0 < height i :=
  div_pos (exp_pos _) (Nat.cast_pos.mpr hb)

lemma log_height (hb : 0 < b) (i : Bucket b) :
    log (height i) = (i.val:ℝ) - log b := by
  rw [height,log_div (exp_pos _).ne' (by positivity),log_exp]

lemma le_height (hb : 0 < b) (hx : 0 ≤ x) (h : x ≤ 1) : x ≤ height (index b x) := by
  rcases hx.eq_or_lt with rfl|hx
  · exact (height_pos hb _).le
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hl := log_le_log (mul_pos hp hx) (mul_le_of_le_one_right hp.le h)
  rw [height,le_div_iff₀ hp,mul_comm,← log_le_iff_le_exp (mul_pos hp hx)]
  simp only [index,min_eq_left (Nat.ceil_mono hl),Nat.le_ceil]

lemma entropy_cost (hb : 0 < b) (hx : 0 ≤ x) :
    x * (log (height (index b x)) - log x) ≤ x + 1/b := by
  by_cases hl : log (b*x) ≤ 0
  · have he : height (index b x) = 1 / b := by
      simp [height,index,Nat.ceil_eq_zero.mpr hl]
    rw [he]
    refine (log_ratio x _ hx (by positivity) (by intros; positivity)).trans ?_
    linarith only [hx]
  have hp : 0 < x := hx.lt_of_ne fun he => hl (by rw [← he,mul_zero,log_zero])
  have hv : ((index b x).val:ℝ) ≤ log (b*x) + 1 :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.ceil_lt_add_one (le_of_not_ge hl)).le
  rw [log_mul (by positivity) hp.ne'] at hv
  rw [log_height hb]
  exact le_trans (mul_le_of_le_one_right hx (by linarith only [hv]))
    (le_add_of_nonneg_right (by positivity))

omit [DecidableEq ι] in
lemma entropy_buckets (p : Law ι) :
    p.H ≤ -p.E (fun i => log (height (index (Fintype.card ι) (p i)))) + 2 := by
  obtain ⟨i,_⟩ := p.exists_pos
  have hb : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have he := sum_le_sum (s := univ) fun j _ => entropy_cost hb (p.nn j)
  simp only [mul_sub,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,p.total,
    mul_one_div,div_self (by positivity : (Fintype.card ι:ℝ) ≠ 0)] at he
  unfold Law.H Law.E
  linarith only [he]

end LogRank.PowersBlocks
