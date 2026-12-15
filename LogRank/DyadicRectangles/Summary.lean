module
public import LogRank.DyadicRectangles.Lists
public import LogRank.DyadicRectangles.Posterior
public import LogRank.DyadicPrice.Alternative
public import LogRank.DyadicMoments.Main

/-!
# A quantitative rectangle condition for nonconstant restricted signs
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
    {f : G → Bool} {w : Law (freq f)} {N T r : ℕ} {L B : ℝ}

lemma shrink {S E Z H O : ℝ} (hL : 1000 ≤ L) (hB : 0 < B) (hBL : B ≤ L)
    (hZ : 0 ≤ Z) (hz : Z ≤ 1/4)
    (he : E ≤ 6144/L^8) (hs : S ≤ 2*(B*E) + 2*Z^2) (hh : H ≤ E)
    (h : 1 ≤ 2*S + (2+8*B)*H + (2+16*B)*O) :
    1 / (4 + 32*B) ≤ O := by
  have h₁ : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have ht : (2+12*B)*E ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2+12*B)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hg : 1000^2*L ≤ L^8 := by
      calc
        _ ≤ L^2 * L := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) hL _) hp.le
        _ = L^3 := by ring
        _ ≤ L^8 := pow_le_pow_right₀ h₁ (by decide)
    linarith only [hg,hL,hBL]
  rw [div_le_iff₀ (by positivity)]
  linarith only [ht,hs,h,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2+8*B),
    pow_le_pow_left₀ hZ hz 2]

/-- The common-sum posterior must find a positive and a negative retained pair. -/
theorem opposite_bound (hG : ∀ x : G, x+x=0)
    (hm : Minimum (spectrum f) w N T (1/L^10))
    (hf : SplitBound (spectrum f) w N B)
    (hd : mean (spectrum f) w N ≤ 48/L^8)
    (hL : 1000 ≤ L) (hn : 1 ≤ N) (hB : 0 < B) (hBL : B ≤ L)
    (hz : 1/Z (spectrum f) w N ≤ 1/4) :
    1 / (4 + 32*B) ≤ opposite (spectrum f) w N (signed f w N) := by
  have hu := signed_sq w N hG
  have ht := truncate hf hB hm.pos hn hu (signed_square w N hG)
  have hs := remove_delta (retained (spectrum f) w N (signed f w N))
    (1/Z (spectrum f) w N)
  refine shrink hL hB hBL (one_div_nonneg.mpr (Z_pos _ _ _).le) hz ?_ ?_
    (omitted _ _ _) (posterior hf hm.pos hn hu)
  · exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 128)).trans_eq (by ring)
  · exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) le_rfl)

variable {p q : Law G}

/-- A clean positive and negative pair necessarily use four distinct letters.
In each crossed pairing, at least one of the two edges dissipates too much. -/
theorem obstruction (hr : Regular p q N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < q x) (hL : 2 ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T)
    {a b c d : G} {u : G → ℝ}
    (he : a+b=c+d) (ha : a ∈ clean p q N (a+b)) (hc : c ∈ clean p q N (c+d))
    (hp : 0 < u a * u b) (hm : u c * u d < 0) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    (1/128 < diss q N a d ∨ 1/128 < diss q N c b) ∧
    (1/128 < diss q N a c ∨ 1/128 < diss q N d b) := by
  have hcd : c ≠ d := by rintro rfl; nlinarith only [hm,sq_nonneg (u c)]
  have hab : a ≠ b := by
    rintro rfl
    exact hcd (add_left_cancel ((hb c).trans ((hb a).symm.trans he)))
  have hac : a ≠ c := by
    rintro rfl
    rw [add_left_cancel he] at hp
    linarith only [hp,hm]
  have had : a ≠ d := by
    rintro rfl
    rw [add_comm c a] at he
    rw [add_left_cancel he] at hp
    rw [mul_comm] at hm
    linarith only [hp,hm]
  have hbc : b ≠ c := by
    rintro rfl
    exact had (add_right_cancel (he.trans (add_comm _ _)))
  have hbd : b ≠ d := by
    rintro rfl
    exact hac (add_right_cancel he)
  refine ⟨⟨hab,hac,had,hbc,hbd,hcd⟩,?_⟩
  have hh := crossed hr hb hw hL hn ht he hac had ha hc
  obtain ⟨⟨p₁,p₂⟩,_⟩ := edge.mp ha
  obtain ⟨⟨p₃,p₄⟩,_⟩ := edge.mp hc
  simpa only [edge,p₁,p₂,p₃,p₄,true_and,not_le] using hh

end LogRank.Dyadic.Rectangle
