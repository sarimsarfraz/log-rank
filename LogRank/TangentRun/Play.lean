module
public import LogRank.TangentRun.Prefix

/-! Iterating a block through all prefixes, with a new alphabet each time. -/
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

variable {b : Block p K C L B H ht μ F} {i : ℕ}
    {T : X → Matrix (Mono W p.n) V ℝ} {Q : Matrix I (Mono W p.n) ℝ}

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
include q hk

lemma Prefix.next (u : Prefix (D := D) b P l i ρ T Q)
    (hi : i < p.T) (hslot : l + p.T ≤ p.N*p.T) (hp : Small P) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ F * root ht)) :
    ∃ (τ : Law X) (T' : X → Matrix (Mono (W ⊕ b.U) p.n) V ℝ)
      (Q' : Matrix I (Mono (W ⊕ b.U) p.n) ℝ), Prefix (D := D) b P l (i+1) τ T' Q' := by
  have hr := u.affordable q hk hi.le
  obtain ⟨τ,A,R,hτ,hs,hc,he⟩ := TangentArray.trial q hk (by omega : l+i ≤ p.N*p.T)
    hp u.control b.possible b.enough b.allowed hr b.size (b.bounded.shift hr)
    (b.trial_pairing q hk hr)
  have hτρ : Shift ρ τ (p.toll K) := hτ
  refine ⟨τ,fun x => TangentFock.step p.s (T x) (R x),Q * (old W b.U p.n)ᵀ,
    u.change.step hτρ ?_,?_,projection_small b.U u.small,?_,?_⟩
  · push_cast
    exact le_of_eq (by ring)
  · rw [← Nat.add_assoc]
    exact hc
  · intro x hx
    exact (projection_step _ _ _ _).trans (u.recover x (hτρ.support hx))
  intro η hη hητ
  exact u.gain q hk hi.le htr hl hs (R := R) (fun x hx => he x (hητ x hx))
    hη (fun x hx => hτρ.support (hητ x hx))

variable {F₀ : X → Matrix (Mono W p.n) V ℝ} {g : Block p K C L B H ht μ F₀}

theorem play (hslot : l + p.T ≤ p.N*p.T)
    (hp : Small P) (htr : Θ.trace ≤ 4) (hl : 1/2 ≤ nuclear (weightedStack μ F₀ * root ht))
    (hc : Control p K D l P g.ν F₀) (hi : i ≤ p.T) :
    ∃ (W' : Type) (_ : Fintype W') (ρ : Law X) (T : X → Matrix (Mono W' p.n) V ℝ)
      (Q : Matrix (Mono W p.n) (Mono W' p.n) ℝ), Prefix (D := D) g P l i ρ T Q := by
  induction i with
  | zero =>
    refine ⟨W,inferInstance,g.ν,F₀,1,?_,hc,(Op.one _).small,?_,?_⟩
    · simpa only [Nat.cast_zero,zero_mul] using Shift.refl g.ν
    · intro x _
      exact Matrix.one_mul _
    intro η _ _
    simp only [earned,Nat.cast_zero,zero_mul]
    exact sq_nonneg _
  | succ i ih =>
    obtain ⟨W',_,ρ,T,Q,u⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨τ,T',Q',h⟩ := Prefix.next q hk u hi hslot hp htr hl
    exact ⟨W' ⊕ g.U,inferInstance,τ,T',Q',h⟩

end LogRank.TangentRun
