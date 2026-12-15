module
public import LogRank.PPTLinear.Spec

/-!
# Limits of matrix powers at a strictly positive spectrum
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Weighted

variable {J : Type} [Fintype J] [DecidableEq J]

def diagonalize (U : Mat J) (d : J → ℂ) := U * diagonal d * Uᴴ

lemma common_basis {U V : Mat J} {d e : J → ℝ}
    (hu : U * Uᴴ = 1) (hu' : Uᴴ * U = 1) (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1)
    (he : diagonalize U (fun i => d i) = diagonalize V (fun i => e i))
    (hp : ∀ i, 0 < e i) :
    (∀ i, 0 < d i) ∧
      ∀ f : ℝ → ℂ, diagonalize U (fun i => f (d i)) = diagonalize V (fun i => f (e i)) := by
  let M := Uᴴ * V
  have hm : diagonal (fun i => (d i:ℂ)) * M = M * diagonal (fun i => (e i:ℂ)) := by
    have h := congrArg (fun A : Mat J => Uᴴ * A * V) he
    simp only [diagonalize,M,Matrix.mul_assoc] at h ⊢
    rw [← Matrix.mul_assoc Uᴴ U,hu',Matrix.one_mul,hv',Matrix.mul_one] at h
    exact h
  have hde (i j : J) (hn : M i j ≠ 0) : d i = e j := by
    have h := congrArg (fun A : Mat J => A i j) hm
    simp only [diagonal_mul,mul_diagonal,mul_comm (M i j)] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ hn h)
  constructor
  · intro i
    have hM : M * Mᴴ = 1 := by
      rw [show M = Uᴴ * V from rfl,conjTranspose_mul,conjTranspose_conjTranspose,
        Matrix.mul_assoc,← Matrix.mul_assoc V Vᴴ,hv,Matrix.one_mul,hu']
    obtain ⟨j,hj⟩ : ∃ j, M i j ≠ 0 := by
      by_contra! h
      simpa [h] using rows_sq hM i
    rw [hde i j hj]
    exact hp j
  intro f
  have hf : diagonal (fun i => f (d i)) * M = M * diagonal (fun j => f (e j)) := by
    ext i j : 1
    rw [diagonal_mul,mul_diagonal]
    by_cases hn : M i j = 0
    · rw [hn,mul_zero,zero_mul]
    rw [hde i j hn,mul_comm]
  have ht := congrArg (fun A => U * A * Vᴴ) hf
  simp only [M,← Matrix.mul_assoc] at ht
  rw [Matrix.mul_assoc _ V Vᴴ,hv,hu] at ht
  simpa only [diagonalize,Matrix.mul_one,Matrix.one_mul] using ht

omit [Fintype J] in
lemma diag_limit {d : ℕ → J → ℂ} {e : J → ℂ}
    (h : ∀ j, Tendsto (fun n => d n j) atTop (𝓝 (e j))) :
    Converges (fun n => diagonal (d n)) (diagonal e) := by
  intro i j
  simp only [diagonal_apply]
  by_cases he : i = j
  · simpa only [he,↓reduceIte] using h j
  simp only [he,↓reduceIte]
  exact tendsto_const_nhds

lemma diag_basis_limit {A : ℕ → Mat J} {U : Mat J} {d : ℕ → J → ℂ} {e : J → ℂ}
    (hu : Converges A U) (hd : ∀ j, Tendsto (fun n => d n j) atTop (𝓝 (e j))) :
    Converges (fun n => diagonalize (A n) (d n)) (diagonalize U e) :=
  (hu.mul (diag_limit hd)).mul hu.adj

lemma basis_norm (G : State J) (i j : J) : ‖G.basisM i j‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [one_pow,← cols_sq G.left j]
  exact single_le_sum (f:=fun i => ‖G.basisM i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)

lemma spectral_subsequence (A : ℕ → State J) :
    ∃ (f : ℕ → ℕ) (U : Mat J) (d : J → ℝ), StrictMono f ∧ U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      Converges (fun n => (A (f n)).basisM) U ∧
      ∀ i, Tendsto (fun n => (A (f n)).eig i) atTop (𝓝 (d i)) := by
  obtain ⟨V,g,hg,hV⟩ := array_compact (fun n (_ : Unit) => (A n).basisM)
    (fun _ _ _ _ => basis_norm _ _ _)
  have hb (n : ℕ) : (A (g n)).eig ∈ Set.Icc (0:J→ℝ) 1 :=
    ⟨(A _).eig_nonneg,(A _).spectrum.le_one⟩
  obtain ⟨d,_,l,hl,hd⟩ := isCompact_Icc.tendsto_subseq hb
  have h := (hV ()).comp hl.tendsto_atTop
  have h₁ := h.mul h.adj
  have h₂ := h.adj.mul h
  simp only [State.right] at h₁
  simp only [State.left] at h₂
  exact ⟨g ∘ l,V (),d,hg.comp hl,h₁.unique (.const _),h₂.unique (.const _),h,
    fun i => tendsto_pi_nhds.mp hd i⟩

end LogRank.PPT.Linear
