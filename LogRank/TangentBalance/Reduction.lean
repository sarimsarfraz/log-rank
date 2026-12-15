module

public import LogRank.TangentBalance.Regular
public import LogRank.TangentBalance.Budget
public import LogRank.TangentBalance.Projection
public import LogRank.TangentBalance.Start

/-!
# Reduction from balanced signs to the tangent initial data
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V]
  {p : Law Y} {ν : Law X} {s : Y → V → ℝ} {t : X → V → ℝ}
  {K C L : ℝ} {D G N J : ℕ} {Θ : Mat V} {M : Matrix Y X ℝ}

/-- Prepare the fixed side once. No cost is charged to the evolving law. -/
theorem prepare (hg : Regularization G) (hc : ScaleCuts.Relative C J) (hC : 1 ≤ C)
    (hk : 2 ≤ K) (hd : 2 ≤ D) (hK : 4096 ≤ log K)
    (hG : (2+(D:ℝ))^(3*G) ≤ log K) (hv : (Fintype.card V : ℝ) ≤ K^D)
    (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M p ν L s t)
    (hL : 1 ≤ L) (hl : K^(1/4:ℝ) < 64 * L^2)
    (hΘ : Θ.PosSemidef) (hT : Θ.trace = 1)
    (hs : Matched p s Θ (K^(1/4:ℝ))) (ht : Matched ν t Θ (K^(1/4:ℝ))) :
    ∃ (μ : Law Y) (P : Mat (V × V)),
      Initial μ (restrict p s) ν (restrict ν t) P K (32*C) D (3*J) := by
  obtain ⟨μ,hμ,hreg⟩ := regularize hg hk hd hG hv p (restrict_bound hs)
  have hb := quarter_large hk hK
  have h₀ : 0 < K^(1/4:ℝ) := by linarith
  have hν : Change ν ν (K^(1/4:ℝ)) :=
    fun x => le_mul_of_one_le_left (ν.nn x) (one_le_exp_iff.mpr h₀.le)
  have hr := (restrict_represents h).ac hμ.ac hν.ac
  have ha := restrict_match hs
  have hb' := restrict_match ht
  have hz (x) (hx : ν x = 0) : restrict ν t x = 0 := by simp [restrict,hx]
  have he := moment_small hm hr hL h₀ hl (restrict_bound hs) (closeness ha hb' hμ hν)
  obtain ⟨P,hp,hi,hs',hv',he'⟩ := square_projection hm hr hL hz (by positivity)
    (he.trans (eighth_large hk hK))
  exact ⟨μ,P,hv,restrict_bound hs,restrict_bound ht,trace_bound μ (restrict_bound hs),
    fun _ => comparison hc hC hk hd hv (restrict_bound hs) hreg,
    hp,hi,hs',hv',mass_bound μ (restrict_bound hs),he',
    fun _ => first_lower hΘ hT ha hb' hb hμ⟩

/-- A uniform obstruction for the initial data rules out the large-scale
alternative of the balance dichotomy, for every pair of original laws. -/
theorem reduction (hg : Regularization G) (hc : ScaleCuts.Relative C J) (hC : 1 ≤ C)
    (hx : Exclude (32*C) (3*J) N) : Rectangles (N+3*G+6) := by
  intro Y X _ _ M K R D hk hd hK hr hm hM p₀ ν₀
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have he : 1 ≤ 2+(D:ℝ) := by linarith
  have hN := (pow_le_pow_right₀ he (show N ≤ N+3*G+6 by omega)).trans hK
  have hG := (pow_le_pow_right₀ he (show 3*G ≤ N+3*G+6 by omega)).trans hK
  obtain ⟨h₁,h₂⟩ := size_budget hd (by omega) hK
  have hb := quarter_large hk h₁
  have hb' : (K^(1/4:ℝ))^4 ≤ K := by
    rw [← rpow_mul_natCast (by linarith : 0 ≤ K)]
    norm_num
  rcases dichotomy hm hM p₀ ν₀ (by linarith) hb' (union_budget hk h₂ hr)
    with h|⟨p,ν,V,_,s,t,Θ,L,hv,hL,hl,hΘ,hT,h,hs,ht⟩
  · exact h
  have hh := (Nat.cast_le.mpr hv).trans (hM.trans hr)
  obtain ⟨μ,P,hp⟩ := prepare hg hc hC hk hd h₁ hG hh hm h hL hl hΘ hT hs ht
  exact (hx hk hd hN hp).elim

end LogRank.TangentBalance
