module
public import LogRank.ParkWalk.Scales
public import LogRank.ParkTwo.Main

/-! One and two observations on a space of exponent two, with a fixed dimension range. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {L : ℝ} {w : Law G}

/-- A uniform one-observation bound with no restriction on the input entropy. -/
theorem one_small (hb : ∀ x : G, x+x=0) (hL : 1000 ≤ L) (hw : w.H ≤ L^29)
    (hs : ∀ U : AddSubgroup G, size U ≤ L^100100 * log 2 → hidden w U ≤ 1/L^11)
    (p : Law G) : inter p w ≤ p.H/32 + 2/L^11 := by
  have h₁ : 1 < L := by linarith
  have hp : 0 < L := by linarith
  rcases le_total (32*w.H) p.H with h|h
  · linarith only [inter_le' p w,h,show 0 ≤ 2/L^11 by positivity]
  obtain ⟨n,hn,hu⟩ := Scales.power_near h₁.le
  obtain ⟨U,hsz,hU⟩ := contraction hb p (show 0 < 1/L^100000 by positivity)
    ((div_lt_one (by positivity)).mpr (one_lt_pow₀ h₁ (by decide))) n
  have hhid := hs U (Scales.size_bound hL p.H_nonneg hu
    (h.trans (mul_le_mul_of_nonneg_left hw (by norm_num))) hsz)
  have hc := mul_le_mul_of_nonneg_right (Scales.coefficient hL (by positivity) hu) p.H_nonneg
  refine (hU w).trans ((add_le_add (add_le_add hc
    (Scales.quotient_error hL hn hw)) hhid).trans_eq ?_)
  ring

lemma factor_estimates (q : Law G) {m n : ℕ} (h : m ≤ n) (U : AddSubgroup G) :
    (q.walk m).H ≤ (q.walk n).H ∧ hidden (q.walk m) U ≤ hidden (q.walk n) U := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [walk_add]
  refine ⟨?_,hidden_conv _ _ _⟩
  rw [conv_comm]
  exact H_conv_ge _ _

/-- Only the longest noise walk needs to obey the small-subgroup test. -/
theorem two_small (hb : ∀ x : G, x+x=0) (hL : 1000 ≤ L)
    (Y : Law G) {T : ℕ} (hT : 0 < T) (hw : (Y.walk T).H ≤ L^29)
    (hs : ∀ U : AddSubgroup G, size U ≤ L^100100 * log 2 →
      hidden (Y.walk T) U ≤ 1/L^11) (p : Law G) :
    condH (p.pair (Y.pair Y)) (fun x => (x.1+x.2.1,x.1+x.2.2)) Prod.fst ≤
      32/15 * (2/L^11 + p.H/T) := by
  refine (two_support Y T hT (1/32) (2/L^11) (by norm_num) p ?_).trans_eq (by ring)
  intro j hj X _
  have h := (factor_estimates Y hj.le ⊥).1.trans hw
  have hl := one_small hb hL h (fun U hu =>
    (factor_estimates Y hj.le U).2.trans (hs U hu)) X
  linarith only [hl]

end LogRank.Park
