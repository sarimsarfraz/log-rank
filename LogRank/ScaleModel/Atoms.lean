module
public import LogRank.ScaleModel.Change

/-! Finite mixtures of atoms under restrictions of the underlying law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy CubeJets SongZhang SongZhang.Gram Finset Real
open scoped Classical Matrix

/-- The terms in an approximation may use arbitrary fields on the current support.
The same terms remain available on a smaller support. -/
structure Dictionary (X V : Type) [Fintype X] [Fintype V] (D : ℝ) where
  atom : Law X → (X → V → ℝ) → Prop
  bound : ∀ {μ a}, atom μ a → Bdd μ a D
  restrict : ∀ {μ ν c a}, Shift μ ν c → atom μ a → atom ν a
  zero : ∀ μ, atom μ 0

namespace Dictionary
variable {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X} {D c L θ : ℝ}
  {S : Dictionary X V D} {k n : ℕ} {a f y : X → V → ℝ}

/-- Sparse nonnegative mixtures with a bound on the sum of coefficients. -/
def Mix (S : Dictionary X V D) (μ : Law X) (L : ℝ) (n : ℕ) (y : X → V → ℝ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ n) (w : Fin k → ℝ) (a : Fin k → X → V → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ L ∧ (∀ i, S.atom μ (a i)) ∧
    ∀ x, y x = ∑ i, w i • a i x

lemma Mix.shift (h : S.Mix μ L n y) (g : Shift μ ν c) : S.Mix ν L n y := by
  obtain ⟨k, hk, w, a, hw, hl, ha, hy⟩ := h
  exact ⟨k, hk, w, a, hw, hl, fun i => S.restrict g (ha i), hy⟩

lemma Mix.mono (h : S.Mix μ L n y) (g : n ≤ k) : S.Mix μ L k y := by
  obtain ⟨m, hm, w, a, hw, hl, ha, hy⟩ := h
  exact ⟨m, hm.trans g, w, a, hw, hl, ha, hy⟩

lemma Mix.zero (S : Dictionary X V D) (μ : Law X) (hL : 0 ≤ L) :
    S.Mix μ L 0 0 := by
  refine ⟨0, le_rfl, 0, 0, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i, ?_⟩ <;>
    simp [hL]

lemma Mix.update (h : S.Mix μ L n y) (ha : S.atom μ a)
    (hL : 0 ≤ L) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    S.Mix μ L (n+1) (y + θ • (L • a - y)) := by
  obtain ⟨k, hk, w, b, hw, hl, hb, hy⟩ := h
  have hu := sub_nonneg.mpr ht'
  refine ⟨k+1, Nat.succ_le_succ hk,
    Fin.cons (θ*L) (fun i => (1-θ) * w i), Fin.cons a b, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact mul_nonneg ht hL
    | succ j => exact mul_nonneg hu (hw j)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hl hu]
  · intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact hb j
  · intro x
    rw [Fin.sum_univ_succ]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.cons_zero,
      Fin.cons_succ, mul_smul, ← Finset.smul_sum, ← hy]
    rw [sub_smul, one_smul, smul_sub]
    abel

/-- A terminal test protects the simultaneous fit against every future law in
the smaller budget and every atom of that new support. -/
def Stationary (S : Dictionary X V D) (μ : Law X) (L c ε : ℝ)
    (f y : X → V → ℝ) : Prop :=
  ∀ ν : Law X, Shift μ ν c → ∀ a, S.atom ν a →
    ν.E (fun x => (f x - y x) ⬝ᵥ (L • a x - y x)) ≤ ε

end Dictionary
end LogRank.ScaleModel
