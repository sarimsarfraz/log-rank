module
public import LogRank.TangentOptimize.Restrict
public import LogRank.TangentOptimize.Denominator

/-! A common denominator by discretizing the squared distance to the center. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def binCost (H R β : ℝ) := (2*H*R)^2/β+1

def lowerEdge (ρ β : ℝ) (i : ℕ) := √(ρ^2 + (i:ℝ)*(β*ρ^2))

variable {H R β ρ : ℝ} {v : Z → ℝ}

lemma lowerEdge_ge (hρ : 0 < ρ) (hb : 0 < β) (i : ℕ) :
    ρ ≤ lowerEdge ρ β i := by
  rw [lowerEdge,le_sqrt hρ.le (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

lemma in_bin (hρ : 0 < ρ) (hb : 0 < β) (v : Z → ℝ) :
    bin ρ β (lowerEdge ρ β ⌊vnorm v^2/(β*ρ^2)⌋₊) v := by
  have hd : 0 < β*ρ^2 := by positivity
  have h₁ := (le_div_iff₀ hd).mp
    (Nat.floor_le (by positivity : 0 ≤ vnorm v^2/(β*ρ^2)))
  have h₂ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (vnorm v^2/(β*ρ^2)))
  unfold bin radial lowerEdge
  rw [sq_sqrt (by positivity), ← vnorm_sq]
  exact ⟨add_le_add le_rfl h₁, by nlinarith only [h₂,
    show 0 ≤ β*(⌊vnorm v^2/(β*ρ^2)⌋₊:ℝ)*(β*ρ^2) by positivity]⟩

lemma choose_bin {f : X → Z → ℝ} (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R) (hb : 0 < β)
    (hf : Bdd μ f (2*H)) :
    ∃ (ν : Law X) (w : ℝ), Change μ ν (log (binCost H R β)) ∧ ρ ≤ w ∧
      ∀ x, 0 < ν x → bin ρ β w (f x) := by
  let N := (2*H*R)^2/β
  let P (i : ℕ) (x : X) := bin ρ β (lowerEdge ρ β i) (f x)
  have h : ∀ x, 0 < μ x → ∃ i ≤ ⌊N⌋₊, P i x := by
    intro x hx
    refine ⟨_,?_,in_bin hρ hb _⟩
    apply Nat.floor_mono
    rw [show vnorm (f x)^2/(β*ρ^2) = (vnorm (f x)*ρ⁻¹)^2/β by field_simp]
    have hh := hf x hx
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (vnorm_nn _) (by positivity))
        (mul_le_mul hh hr (by positivity) ((vnorm_nn _).trans hh)) 2) hb.le
  have hn : 0 ≤ N := by unfold N; positivity
  obtain ⟨ν,i,hν,hi⟩ := choose_cover P (by unfold binCost; positivity : 0 < binCost H R β)
    (add_le_add (Nat.floor_le hn) le_rfl) h
  exact ⟨ν,_,hν,lowerEdge_ge hρ hb i,hi⟩

end LogRank.TangentOptimize
