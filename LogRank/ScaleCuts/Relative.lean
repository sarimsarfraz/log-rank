module
public import LogRank.ScaleCuts.Average

/-! Relative comparison of two dependent inputs with independent copies. -/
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

theorem relative_of_operator (h : Operator C L) (hC : 0 ≤ C)
    {C' : ℝ} {L' : ℕ} (hc : C ≤ C') (hl : liftDegree C * L ≤ L') (hn : 16 ≤ L') :
    Relative C' L' := by
  intro X U V Z _ _ _ _ K D R a ε hk hD hR ha ha' hε hε' hL hu hv hz μ u v A hA hw hs
  let B := 2+D+1/a+log (2*R/ε)
  let M := multiplier C D a
  let δ := ε / loss 0 M
  have hm : 1 ≤ M := multiplier_ge hC hD ha
  have hf := loss_ge 0 hm
  have hd : 0 < δ := div_pos hε (by linarith)
  have hd' : δ ≤ 1 := (div_le_one (by linarith : 0 < loss 0 M)).mpr (hε'.trans hf)
  have ht : 0 ≤ log (2*R/ε) := log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have hi := (one_le_div ha).mpr ha'
  have hb : 4 ≤ B := by unfold B; linarith
  have hr : Room K a B := ⟨hk,ha,hb,by unfold B; linarith,
    (pow_le_pow_right₀ (by linarith) hn).trans hL⟩
  have hL' := raise_precision (q := 0) hC hD ha hb (by unfold B; linarith)
    hr.inv (by norm_num; linarith) hR hε hε' le_rfl hl hL
  have he := h hk hD hR ha ha' hd hd' hL' hu hv hz μ u A hA
    (fun x hx => (hw x hx).1) hs
  have hh := weighted_average (by linarith : 0 ≤ R) hA hw he
  have hsmall : M*δ = ε/2 := by
    have hm' : 0 < M := by linarith
    simp only [δ,loss,Nat.cast_zero,zero_add,pow_one]
    field_simp
  have hx := hr.exception (by linarith : 0 < R) hε (by unfold B; linarith)
  apply hh.trans
  change M^2 * _ + (M * δ)^2 + _ ≤ _
  rw [hsmall,add_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (μ.E_nonneg fun _ => μ.E_nonneg fun _ => sq_nonneg _)
    exact pow_le_pow_left₀ (by linarith) (multiplier_mono hc hD ha) _
  nlinarith only [hx,sq_nonneg ε]

end LogRank.ScaleCuts
