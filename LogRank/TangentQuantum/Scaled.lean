module
public import LogRank.TangentQuantum.Compression

/-! Scaling the compressed subspaces and enlarging the error budgets. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {K e D τ L R δ : ℝ} {m : ℕ} {s : Signal μ S} {f : X → E → ℝ}
  {A : Matrix (U × Y × S) E ℝ}

omit [Fintype X] [Fintype U] [Fintype Y] [Fintype S] [Fintype E] in
lemma tilt_scale (b : ℝ) (A : Matrix (U × Y) E ℝ) :
    tilt (b • A) = b • tilt A := by ext; rfl

omit [Fintype U] [Fintype Y] in
lemma observe_scale (b : ℝ) (A : Matrix (U × Y × S) E ℝ) (s : Signal μ S) (f : X → E → ℝ) :
    observe (b • A) s f = fun x => b • observe A s f x := by
  ext x i
  simp only [observe, coherent, contract, regroup, mulVec, dotProduct, of_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Admissible.mono {A : Matrix (U × Y) E ℝ} (h : Admissible A L) (hh : L ≤ R) :
    Admissible A R := ⟨h.1,h.2.mono hh⟩

lemma Compressed.mono {f : X → Y → ℝ} (h : Compressed μ f L τ)
    (hr : L ≤ R) (hd : τ ≤ δ) : Compressed μ f R δ := by
  obtain ⟨I,i,A,hc,ha,ht⟩ := h
  exact ⟨I,i,A,hc.trans hr,ha,ht.trans hd⟩

lemma unscale {g : X → Y → ℝ} (hl : 0 < L)
    (h : rms μ (fun x => L⁻¹ • g x) ≤ τ) :
    rms μ g ≤ L*τ := by
  rw [rms_smul,abs_of_pos (by positivity),inv_mul_le_iff₀ hl] at h
  exact h

lemma Compressed.unscale {g : X → Y → ℝ} (hl : 0 < L)
    (h : Compressed μ (fun x => L⁻¹ • g x) R τ) :
    Compressed μ g R (L*τ) := by
  obtain ⟨I,i,B,hc,hb,ht⟩ := h
  refine ⟨I,i,B,hc,hb,TangentQuantum.unscale hl ?_⟩
  simpa only [Matrix.mulVec_smul,smul_sub] using ht

lemma scaled_pair (hl : 0 < L) (ha : Op A L) (ht : Op (√(Fintype.card U : ℝ) • tilt A) L) :
    Op (L⁻¹ • A) 1 ∧ Op (√(Fintype.card U : ℝ) • tilt (L⁻¹ • A)) 1 := by
  have hh : 0 ≤ L⁻¹ := by positivity
  have h₁ := ha.scale hh
  have h₂ := ht.scale hh
  rw [inv_mul_cancel₀ hl.ne'] at h₁ h₂
  rw [tilt_scale, smul_comm]
  exact ⟨h₁,h₂⟩

lemma Program.compress (p : Program U Y s f K e D m)
    (hl : 0 < L) (ha : Op A L) (ht : Op (√(Fintype.card U : ℝ) • tilt A) L)
    (hτ : 0 < τ) (htl : τ ≤ 1) :
    Compressed μ (observe A s f) (cost m D τ * Fintype.card Y / Fintype.card U) (L*τ) := by
  obtain ⟨h₁,h₂⟩ := scaled_pair hl ha ht
  apply Compressed.unscale hl
  rw [← observe_scale]
  exact p.rank h₁ h₂ hτ htl

lemma Program.approx (p : Program U Y s f K e D m)
    (hl : 0 < L) (ha : Op A L) (ht : Op (√(Fintype.card U : ℝ) • tilt A) L)
    (hτ : 0 < τ) (htl : τ ≤ 1) :
    ∃ C : Mat (U × Y), Admissible C (√(cost m D τ)) ∧
      rms μ (fun x => observe A s f x - C *ᵥ observe A s f x) ≤ L*τ := by
  obtain ⟨h₁,h₂⟩ := scaled_pair hl ha ht
  obtain ⟨C,hc,hb⟩ := p.marginal h₁ h₂ hτ htl
  refine ⟨C,hc,unscale hl ?_⟩
  simpa only [observe_scale,Matrix.mulVec_smul,smul_sub] using hb

end LogRank.TangentQuantum
