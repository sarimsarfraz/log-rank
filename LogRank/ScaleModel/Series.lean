module
public import LogRank.ScaleModel.Representation

/-! Extracting a tensor coefficient from an arbitrary finite power series. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z V J I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  [Fintype J] {p q n : ℕ} {R D P S : ℝ}

private lemma coeff_match {s : Finset I} {d : I → ℕ} {f : ℕ → ℝ} {g : I → ℝ}
    (h : ∀ t : ℝ, ∑ i ∈ range (n+1), t^i * f i = ∑ i ∈ s, t^(d i) * g i)
    (hp : p ≤ n) : f p = ∑ i ∈ s with d i = p, g i := by
  have he : ∑ i ∈ range (n+1), Polynomial.monomial i (f i) =
      ∑ i ∈ s, Polynomial.monomial (d i) (g i) := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using h t
  have hh := congrArg (fun Q : Polynomial ℝ => Q.coeff p) he
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply] at hh
  simpa [sum_filter, hp] using hh

omit [Fintype Z] [Fintype H] in
lemma matrix_coeff {s : Finset I} {d : I → ℕ} {f : ℕ → Matrix Z H ℝ} {g : I → Matrix Z H ℝ}
    (h : ∀ t : ℝ, ∑ i ∈ range (n+1), t^i • f i = ∑ i ∈ s, t^(d i) • g i)
    (hp : p ≤ n) : f p = ∑ i ∈ s with d i = p, g i := by
  ext z j
  rw [Matrix.sum_apply]
  refine coeff_match (f := fun i => f i z j) (g := fun i => g i z j) ?_ hp
  intro t
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun A : Matrix Z H ℝ => A z j) (h t)

omit [Fintype Z] in
lemma jet_coeff {A : Coeff n U H Z} {u v : U → ℝ}
    {s : Finset I} {d : I → ℕ} {g : I → Matrix Z H ℝ}
    (h : ∀ t : ℝ, atPower A (u + t • v) = ∑ i ∈ s, t^(d i) • g i)
    (hp : p ≤ n) : atPower (jet A u p) v = ∑ i ∈ s with d i = p, g i :=
  matrix_coeff (f := fun i => atPower (jet A u i) v) (fun t =>
    (atPower_line A u v t).symm.trans (h t)) hp

omit [Fintype Z] in
lemma jet_unique {A : Coeff n U H Z} {u v : U → ℝ} {g : ℕ → Matrix Z H ℝ}
    (h : ∀ t : ℝ, atPower A (u + t • v) = ∑ i ∈ range (n+1), t^i • g i)
    (hp : p ≤ n) : atPower (jet A u p) v = g p := by
  simpa [hp] using jet_coeff (d := id) h hp

lemma jet_bound {A : Coeff n U H Z} {u : U → ℝ} {p : ℕ}
    (h : Rep p (atPower (jet A u p)) R) : Op (jet A u p) R := by
  simpa only [canonical_jet] using h.canonical

lemma jet_estimate {A : Coeff n U H Z} {u : U → ℝ} {s : Finset I}
    {d : I → ℕ} {F : I → (U → ℝ) → Matrix Z H ℝ} {r : I → ℝ}
    (h : ∀ v (t : ℝ), atPower A (u + t • v) = ∑ i ∈ s, t^(d i) • F i v)
    (hp : p ≤ n) (hr : ∀ i ∈ s, d i = p → Rep p (F i) (r i)) :
    Op (jet A u p) (∑ i ∈ s with d i = p, r i) := by
  have hs : ∀ i ∈ s.filter (fun i => d i = p), Rep p (F i) (r i) :=
    fun i hi => hr i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  apply jet_bound
  exact (Rep.sum hs).congr fun v => (jet_coeff (d := d) (g := fun i => F i v) (h v) hp).symm

lemma jet_estimate_count {A : Coeff n U H Z} {u : U → ℝ} {s : Finset I}
    {d : I → ℕ} {F : I → (U → ℝ) → Matrix Z H ℝ}
    (h : ∀ v (t : ℝ), atPower A (u + t • v) = ∑ i ∈ s, t^(d i) • F i v)
    (hp : p ≤ n) (hR : 0 ≤ R) (hr : ∀ i ∈ s, d i = p → Rep p (F i) R) :
    Op (jet A u p) (s.card * R) := by
  apply (jet_estimate (r := fun _ => R) h hp hr).mono
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hR

omit [Fintype Z] in
lemma jet_zero (A : Coeff n U H Z) (u v : U → ℝ) :
    atPower (jet A u 0) v = atPower A u := by
  have h := subset_power A (Nat.sub_add_cancel (Nat.zero_le n)) ∅ rfl u v
  rw [jet_eq _ _ (Nat.zero_le n), atPower_coef_smul, ← h, ← canonical_power A]
  simp [atPower, power]

omit [Fintype Z] in
lemma jet_top (A : Coeff n U H Z) (u v : U → ℝ) :
    atPower (jet A u n) v = atPower A v := by
  have h := subset_power A (Nat.sub_add_cancel (le_refl n)) univ (by simp) u v
  rw [jet_eq _ _ le_rfl, atPower_coef_smul, ← h, ← canonical_power A]
  simp [atPower, power]

omit [Fintype Z] in
lemma jet_top_eq (A : Coeff n U H Z) (u : U → ℝ) :
    jet A u n = canonical A := by
  simpa only [canonical_jet] using canonical_ext (jet_top A u)

lemma op_jet_zero_iff (A : Coeff n U H Z) (u : U → ℝ) :
    Op (jet A u 0) P ↔ Op (atPower A u) P := by
  refine ⟨fun h => ?_, fun h => jet_bound ((h.rep_const U).congr fun v => (jet_zero A u v).symm)⟩
  simpa only [jet_zero, pow_zero, mul_one] using h.atPower u

end LogRank.ScaleModel
