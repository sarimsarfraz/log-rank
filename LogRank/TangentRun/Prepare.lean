module
public import LogRank.TangentRun.Block
public import LogRank.TangentBalance.Spec

/-! Preparing one block from balanced initial data and a regular coefficient array. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hsearch : Search C L B H)
include q hk hsearch

/-- The fixed metric is changed to orthonormal coordinates only for the search.
The test is immediately lifted back to physical coordinates. -/
theorem start_test (hj : j ≤ p.N) (hw : p.Window j r)
    (h : Regular p K r μ F) {R : Mat V} {Ω : State V}
    (hm : Metric (weightedStack μ F) ht s R Ω)
    (hW : Width μ (fun x => coords (F x)) (K^p.D₀))
    (ha : 8*p.δ ≤ a) (hv : a^2/4 < μ.E (fun x => fnorm (center μ (fun i => F i * R) x)^2)) :
    ∃ b : Block p K C L B H ht μ F,
      Shift μ b.ν (1+K^(r-p.σ-p.σ)) ∧ p.Window (j+1) (b.a-18*p.σ) := by
  have hd : Width μ (fun x => coords (F x * R)) (K^p.D₀) := by
    apply (hW.map ((1 : Mat I) ⊗ₖ Rᵀ)).congr
    exact fun x _ => (coords_right _ _).symm
  let t := hd.storage
  have hr := q.window_lower hj hw
  obtain ⟨ρ,hρ,hy,hs,hl,he⟩ := h.unit q hk hr hm.bounded t hm.average ha hv
  obtain ⟨ν,u,U,hu,m,Z,hn,hT⟩ := hsearch (t.unitField 2) hk q.D₀_ge (q.search_lower hr)
    (by linarith [hw.2,q.σ_pos]) q.δ_pos q.δ_le q.σ_pos q.sigma q.m₀_pos q.degree q.search
    t.size hy hs hl he
  have hν : Shift ρ ν (K^(r-p.σ-p.σ)) := hn
  have hx := hρ.trans hν
  have hz : Bdd ν Z 1 := hT.2.2.2.2.2.2.1
  have hh (x : X) (hx : 0 < ν x) : fnorm (TangentClip.test t.A Z x) ≤ 1 := by
    rw [TangentClip.test_norm t.iso]
    exact hz x hx
  obtain ⟨N,hN⟩ := certificate hh Ω q.R_pos
  have hst (η : Law X) (hη : Shift ν η (K^(u-16*p.σ))) :
      Stable μ η (fun x => F x * R) p.εcov :=
    h.stable q hk hr hm.bounded (hx.step hη (q.block_cost hk hr hT.2.1))
  exact ⟨⟨ν,u,q.test_lower hr hT.1,U,t.space,t.A,t.iso,t.small,t.size,s,R,Ω,hm,
    t.unitField 2,hy.shift hν,fun x hx' => decode_half t x (hx.support hx'),
    Z,m,r-p.σ,hT,N,hN,hst⟩,hx,q.window_next hw hT.1 hT.2.1⟩

variable {μ₀ : Law Y} {v : Y → V → ℝ} {ν₀ : Law X} {t : X → V → ℝ}

theorem prepare (hi : TangentBalance.Initial μ₀ v ν₀ t P K C₀ D L₀)
    (hj : j ≤ p.N) (hw : p.Window j r) (hl : l ≤ p.N*p.T)
    {T : X → Matrix (Mono W p.n) V ℝ} (hc : Control p K D l P μ T)
    (h : Regular p K r μ T)
    (hn : 1/2 ≤ nuclear (weightedStack μ T * root (second_psd μ₀ v))) :
    ∃ b : Block p K C L B H (second_psd μ₀ v) μ T,
      Shift μ b.ν (1+K^(r-p.σ-p.σ)) ∧ p.Window (j+1) (b.a-18*p.σ) := by
  obtain ⟨s,A,Ω,hm,hv⟩ := TangentFront.prepare q.n_ge
    (hi.relative p.η q.η_pos q.η_le q.relative) hi.trace
    (by linarith [q.H_ge] : 1 ≤ p.H) (hc.norm q hl) hn q.accuracy hi.symm hi.mass hi.residual
    (hc.norm_bad q hl) q.projection
  exact start_test q hk hsearch hj hw h hm ((hc.width q hk hl).mono (total_le q hk))
    (by linarith only [q.signal]) hv

end LogRank.TangentRun
