module

public import LogRank.TangentAlgebra.Mixed

/-!
# Bounding each crossed trace by scalar coefficients
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
  {n : ℕ} {Z : Mat (A → W)} {D : Family A W} {S : Finset A} {p q : Blocks A}

lemma ip_turn {I J : Type} [Fintype I] [Fintype J] (X Y : Mat (I × J)) :
    ip (turn X) (turn Y) = ip X Y := ip_pull (Equiv.prodComm _ _) _ _

lemma free_bound (d : Admissible D) (hz : Z.PosSemidef) (hn : ip Z (whole n D) = 1)
    (S : Finset A) :
    probe (turn (cutOp S Z)) (assemble n D Sᶜ) (assemble n D S) ≤ 1 := by
  have ht := ip_dom hz (uncrossed_dom n d S)
  rw [hn,← ip_pull (cutWords W S).symm Z (uncrossed n D S),uncrossed,pull_cancel] at ht
  rw [probe,← turn_kron,ip_turn]
  exact ht

abbrev otherOrder (W : Type) (S P Q : Finset A) :=
  (halfWords W Sᶜ P).symm.prodCongr (halfWords W S Q).symm

abbrev slice (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) :=
  onSlice D S p ⊗ₖ assemble n D (S \ covered p)

lemma slice_bound (d : Admissible D) (hz : Z.PosSemidef) (hn : ip Z (whole n D) = 1)
    (hp : p ∈ crossings S) (hq : q ∈ crossings S) :
    (coeff n (sliced Sᶜ p)^2 * coeff n (sliced S q)^2) *
      ip (pull (otherOrder W S (covered p) (covered q)) (turn (cutOp S Z)))
        (slice n D Sᶜ p ⊗ₖ slice n D S q) ≤ 1 := by
  have hw := pull_psd (otherOrder W S (covered p) (covered q))
    (turn_psd (pull_psd (cutWords W S).symm hz))
  have h₁ := pull_slice n d (crossings_compl hp)
  have h₂ := pull_slice n d hq
  have hb := probe_mono hw
    ((kron_psd (onSlice_pd d (crossings_compl hp)).posSemidef
      (assemble_pd n d _).posSemidef).smul (sq_nonneg _))
    ((kron_psd (onSlice_pd d hq).posSemidef
      (assemble_pd n d _).posSemidef).smul (sq_nonneg _))
    (pull_psd _ (assemble_pd n d _).posSemidef)
    (pull_psd _ (assemble_pd n d _).posSemidef) h₁ h₂
  rw [otherOrder,probe_pull,probe_smul,← mul_assoc] at hb
  exact hb.trans (free_bound d hz hn _)

def crossRatio (n : ℕ) (S : Finset A) (p q : Blocks A) : ℝ :=
  coeff n p ^ 2 * coeff n q ^ 2 *
    (4 * limit n (mixedSlot S (covered p) (covered q)).card) /
      (coeff n (sliced Sᶜ p)^2 * coeff n (sliced S q)^2)

private lemma scalar_cross {a b t x y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t)
    (hx : x ≤ t*y) (hy : b*y ≤ 1) : a*x ≤ a*t/b := by
  rw [le_div_iff₀ hb]
  calc
    _ ≤ a * (t*y) * b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx ha) hb.le
    _ = a*t*(b*y) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ha ht) hy

theorem crossed_trace [DecidableEq W] (d : Profile D) (hz : Z.PosSemidef)
    (hn : ip Z (whole n D) = 1) (h : Controlled n D Z)
    (hp : p ∈ crossings S) (hq : q ∈ crossings S) :
    ip (sideTerm n D S p ⊗ₖ sideTerm n D S q) (swapped S Z) ≤ crossRatio n S p q := by
  rw [swapped_pair,probe_reindex (halfWords W S (covered p)).symm
    (halfWords W Sᶜ (covered p)).symm (halfWords W Sᶜ (covered q)).symm
    (halfWords W S (covered q)).symm]
  change probe (interleave (pull (halves W S (covered p)) _)
    (pull (otherOrder W S (covered q) (covered q)) _)) _ _ ≤ _
  rw [otherOrder,side_halves,other_halves,probe_scale,probe,ip_smul,← probe,crossRatio]
  refine scalar_cross (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (pow_pos (coeff_pos _ _) _) (pow_pos (coeff_pos _ _) _))
    (mul_nonneg (by norm_num) (limit_pos _ _).le) ?_ (slice_bound d.adm hz hn hp hq)
  have hu := pull_psd (cutWords W S).symm hz
  have hv := probe_crossed (acrossBlocks_pd d.adm (mem_crossings.mp hp).1 S).posSemidef
    (turn_psd (acrossBlocks_pd d.adm (mem_crossings.mp hq).1 S).posSemidef)
    (assemble_pd n d.adm (S \ covered p)).posSemidef
    (assemble_pd n d.adm (Sᶜ \ covered p)).posSemidef
    (assemble_pd n d.adm (Sᶜ \ covered q)).posSemidef
    (assemble_pd n d.adm (S \ covered q)).posSemidef
    (pull_psd (mixedHalf W S (covered p) (covered q)) hu)
    (pull_psd (otherOrder W S (covered p) (covered q)) (turn_psd hu))
    (mul_nonneg (by norm_num) (limit_pos _ _).le)
    (h.mixed d.adm hz S (covered p) (covered q))
  rw [d.across_right hp,d.across_left hq] at hv
  exact hv

end LogRank.TangentAlgebra

