module
public import LogRank.TangentArity.ComplexTest

/-! The regularity and isotropy bounds applied to an approximation error. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {μ : Law X} {u : Signal μ I} {k q δ R : ℝ} {F : Matrix Y I ℝ}

lemma image_iso (hu : u.ensemble.Isotropic 2) (F : Matrix Y I ℝ) :
    μ.E (fun x => vnorm (F *ᵥ u.v x)^2) ≤ 2*hs2 F/Fintype.card I := by
  simp only [hs2_tr,vnorm_sq,← quad_gram]
  exact hu _ (gram_psd _)

lemma image_mean (hu : u.ensemble.Isotropic 2)
    (hh : hs2 F ≤ 12*Fintype.card I*δ^2) :
    μ.E (fun x => vnorm (F *ᵥ u.v x)^2) ≤ 24*δ^2 := by
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (PowersEntropy.State.rank_pos
    u.ensemble.state |>.trans_le (rank_le_card_height _))
  refine (image_iso hu F).trans ((div_le_iff₀ hd).mpr ?_)
  linarith only [hh]

lemma image_usual (g : Room k q) (hc : Scalar μ k 1 u.v) (h : Op F q)
    (hr : 0 ≤ R)
    (he : μ.E (fun x => vnorm (F *ᵥ u.v x)^2) + 1/q^8 ≤ R^2) :
    Usual μ q 80000 (fun x => vnorm (F *ᵥ u.v x) ≤ R) := by
  have hq := g.pos
  have h₀ := norm_tail hc h hq (by positivity : 0 < 1/q^8)
  have h₁ : 1 ≤ exp (q^100) := one_le_exp_iff.mpr (by positivity)
  refine (μ.prob_mono ?_).trans (h₀.trans
    ((le_mul_of_one_le_left (by positivity) h₁).trans g.gridCost))
  exact fun _ h' => lt_of_not_ge fun hh => h' (le_of_sq_le_sq (hh.trans he) hr)

lemma error_usual (g : Room k q) (hc : Scalar μ k 1 u.v) (h : Op F q)
    (he : 1/q ≤ δ) (hm : μ.E (fun x => vnorm (F *ᵥ u.v x)^2) ≤ 24*δ^2) :
    Usual μ q 80000 (fun x => vnorm (F *ᵥ u.v x) ≤ 5*δ) := by
  have hq := g.pos
  have hd : 0 < δ := (by positivity : 0 < 1/q).trans_le he
  refine image_usual g hc h (by positivity) ?_
  have h₁ : 1/q^8 ≤ δ^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (g.mono (by decide))
  linarith only [h₁,hm]

lemma image_linear (g : Room k q) (hc : Scalar μ k 1 u.v)
    (hu : u.ensemble.Isotropic 2) (h : Op F q)
    (hh : hs2 F ≤ 9*Fintype.card I) :
    Usual μ q 80000 (fun x => vnorm (F *ᵥ u.v x) ≤ 5) := by
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (PowersEntropy.State.rank_pos
    u.ensemble.state |>.trans_le (rank_le_card_height _))
  have h₀ : μ.E (fun x => vnorm (F *ᵥ u.v x)^2) ≤ 18 :=
    (image_iso hu F).trans ((div_le_iff₀ hd).mpr (by linarith only [hh]))
  refine image_usual g hc h (by norm_num) ?_
  linarith only [h₀,one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n:=8) g.one)]

lemma image_constant (g : Room k q) (hc : Scalar μ k 1 u.v)
    (hu : u.ensemble.Isotropic 2) (h : Op F q)
    (hid : q^50 ≤ (Fintype.card I:ℝ)) (h₁ : Fintype.card Y = 1) (he : 1/q ≤ δ) :
    Usual μ q 80000 (fun x => vnorm (F *ᵥ u.v x) ≤ 5*δ) := by
  have hq := g.pos
  refine error_usual g hc h he (image_mean hu ?_)
  have ht := h.hs_bound
  rw [h₁,Nat.cast_one,one_mul] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul
    (mul_le_mul_of_nonneg_left hid (by norm_num : (0:ℝ) ≤ 12))
    (pow_le_pow_left₀ (by positivity) he 2) (by positivity) (by positivity)))
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),← pow_add]
  exact (g.mono (by decide : 2+2 ≤ 50)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end LogRank.TangentArity.Cut
