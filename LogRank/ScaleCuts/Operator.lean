module
public import LogRank.ScaleCuts.Union

/-! A single exceptional set for all directions of a regularized pencil. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

theorem operator_of_cover (h : Cover C L) {C' : ℝ} {L' : ℕ}
    (hc : 4*C ≤ C') (hl : 2*L ≤ L') (hn : 16 ≤ L') : Operator C' L' := by
  intro X U V Z _ _ _ _ K D R a ε hk hD hR ha ha' hε hε' hL hu hv hz μ w A hA hu' hw
  rw [show 2*R/ε = 2*(R/ε) by ring] at hL
  have h₀ : 4 ≤ R/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hp : 0 < R/ε := by linarith
  have ht := room_of_pencil hk hD h₀ ha ha' hn hL
  let B := 2+D+1/a+log (2*(R/ε))
  have hb : 4 ≤ B := ht.four
  have hlg : log (R/ε) ≤ log (2*(R/ε)) := log_le_log hp (by linarith)
  have hlg' := log_nonneg (by linarith : 1 ≤ R/ε)
  have hr : log (R/ε) ≤ B := by unfold B; linarith [ht.inv,one_div_pos.mpr ha]
  have hL' : (2+D+1/(a/4)+log (2*(R/ε)))^L ≤ log K := by
    have he : 1/(a/4) = 4*(1/a) := by ring
    apply le_trans _ hL
    calc
      _ ≤ (B^2)^L := by
        apply pow_le_pow_left₀ (by rw [he]; linarith [one_div_pos.mpr ha])
        rw [he]
        have h₁ : 1/a ≤ B := ht.inv
        have h₂ : 2+D+1/a+log (2*(R/ε)) = B := rfl
        nlinarith only [h₁,h₂,hb]
      _ ≤ B^L' := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hl
  obtain ⟨P,H,hP,h₁,h₂,h₃⟩ := precondition hA (by linarith) hε μ w
  have he := finite_tests h hk hD h₀ (by positivity : 0 < a/4) (by linarith)
    hL' hu hv hz hP hu' hw h₁
  apply le_trans _ (he.trans (ht.pencil_union hp hr))
  apply μ.prob_mono
  rintro x ⟨v,hv⟩
  refine ⟨H *ᵥ v,?_⟩
  rw [h₂]
  have hM : multiplier C D (a/4) ≤ multiplier C' D a := by
    rw [show multiplier C D (a/4) = multiplier (4*C) D a by unfold multiplier; ring_nf]
    exact multiplier_mono hc hD ha
  apply lt_of_mul_self_lt_mul_self₀ (show 0 ≤ pulse A (w x) v from vnorm_nn _)
  rw [← sq,← sq,mul_pow,h₃]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold multiplier; positivity) hM 2)
    (by rw [← h₃]; exact sq_nonneg _)) hv

end LogRank.ScaleCuts
