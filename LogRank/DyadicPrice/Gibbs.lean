module
public import LogRank.DyadicPrice.Mean

/-! A maximizing law on every complete fiber, with an entropy bound independent of group size. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable (w : Law G) (N : ℕ) (h : G)

lemma k_sq (a : G) :
    k w N a (h-a)^2 = exp (price w N h - (price w N a + price w N (h-a))) := by
  rw [k,add_sub_cancel, sq,← exp_add]
  congr 1
  ring

def splitMass := ∑ a, k w N a (h-a)^2

lemma splitMass_one : 1 ≤ splitMass w N h := by
  have h0 := single_le_sum (s := univ) (f := fun a => k w N a (h-a)^2)
    (fun a _ => sq_nonneg _) (mem_univ (0:G))
  rw [k_sq,price_zero,zero_add,sub_zero,sub_self,exp_zero] at h0
  exact h0

lemma splitMass_pos : 0 < splitMass w N h := zero_lt_one.trans_le (splitMass_one w N h)

def splitLaw : Law G where
  mass a := k w N a (h-a)^2 / splitMass w N h
  nn a := div_nonneg (sq_nonneg _) (splitMass_pos _ _ _).le
  total := by rw [← sum_div]; exact div_self (splitMass_pos _ _ _).ne'

lemma split_identity :
    log (splitMass w N h) = (splitLaw w N h).H + price w N h -
      (splitLaw w N h).E (fun a => price w N a + price w N (h-a)) := by
  have hm (a : G) :
      log (splitLaw w N h a) = price w N h -
      (price w N a + price w N (h-a)) - log (splitMass w N h) := by
    change log (k w N a (h-a)^2 / _) = _
    rw [k_sq,log_div (exp_pos _).ne' (splitMass_pos _ _ _).ne',log_exp]
  have hs := E_log (splitLaw w N h)
  simp only [hm,E_sub,E_const] at hs
  linarith only [hs]

theorem splits_entropy (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) :
    (splitLaw w N h).H ≤ 2*(w.walk (topTime N)).H + D w h := by
  have hh := log_nonneg (splitMass_one w N h)
  rw [split_identity] at hh
  linarith only [hh,pair_lower (splitLaw w N h) hw hn h,price_le hw N h]

end LogRank.Dyadic
