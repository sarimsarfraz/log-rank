module
public import LogRank.TangentOptimize.Choose

/-! The large-bin, small-variance branch improves the same active group. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

namespace Chosen
variable {t} {w : ℝ} (p : t.Chosen n ν η q b f w)
include p

lemma next_norm : Bdd η (nextField (fstMap A B q) (b q) w f) 1 :=
  fun x hx => (p.common x hx).norm ((t.rad_pos q).trans_le p.scale) t.costs.precision'

lemma recentered {τ : Law X} (hτ : Change η τ (t.K^(t.α+t.σ))) (hs : 2*t.rad q < w)
    (hl : τ.E (fun x => vnorm (nextField (fstMap A B q) (b q) w f x -
      mean τ (nextField (fstMap A B q) (b q) w f))^2) < 1/400) : t.ready (n+1) := by
  have hτ' : τ.AC ν := (p.move.trans hτ).ac
  have hf : Bdd τ f t.H := fun x hx => (p.active.bounds (hτ' x hx)).1
  obtain ⟨ζ,c,hζ,hc,hg⟩ := gain (t.rad_pos q) hs (fst_op A B q) hf
    (fun x hx => p.common x (hτ.ac x hx)) hl
  have hn : J ≤ n+1+pos q := by have := p.active.length; omega
  refine ⟨ζ,q,Function.update b q c,f,hn,t.spent_gain p.active.spent p.move hτ hζ,?_,?_⟩
  · intro j
    by_cases he : j = q
    · subst j
      simpa only [Function.update_self] using hc
    · rw [Function.update_of_ne he]
      exact p.active.centers j
  · intro x hx
    have h := p.active.lower x (hτ' x (hζ.ac x hx))
    change t.level n (pos q) ≤ baseline _ (total t.F (pos q) b (f x)) _ _ - _ at h
    change t.level (n+1) (pos q) ≤
      baseline _ (total t.F (pos q) (Function.update b q c) (f x)) _ _ -
      charge _ _ (_ - Function.update b q c q)
    rw [t.level_up,recenter_total,Function.update_self]
    linarith only [h,hg x hx]

end Chosen

end Trial

end LogRank.TangentOptimize
