module
public import LogRank.TangentOptimize.Spec

/-! Selection from a finite cover and a single simultaneous Markov restriction. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


lemma restrict {P : X → Prop} {T : ℝ} (ht : 0 < T) (hp : T⁻¹ ≤ μ.prob P) :
    ∃ ν : Law X, Change μ ν (log T) ∧ ∀ x, 0 < ν x → P x := by
  have h := (inv_pos.mpr ht).trans_le hp
  refine ⟨μ.condition P,(change_condition P h).mono ?_,
    fun x hx => ((μ.condition_pos_iff P h x).mp hx).2⟩
  have ht' := log_le_log (inv_pos.mpr ht) hp
  rw [log_inv] at ht'
  linarith

lemma choose_cover {T : ℝ} {n : ℕ} (P : ℕ → X → Prop) (ht : 0 < T)
    (hn : (n:ℝ)+1 ≤ T) (hp : ∀ x, 0 < μ x → ∃ i ≤ n, P i x) :
    ∃ (ν : Law X) (i : ℕ), Change μ ν (log T) ∧ ∀ x, 0 < ν x → P i x := by
  have h : (1:ℝ) ≤ ∑ i ∈ range (n+1), μ.prob (P i) := by
    simp only [Law.prob_E,← Law.E_sum_finset]
    refine μ.le_E_of_forall_le fun x hx => ?_
    obtain ⟨i,hi,he⟩ := hp x hx
    refine le_trans ?_ (single_le_sum (f := fun j => if P j x then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (mem_range.mpr (Nat.lt_succ_of_le hi)))
    exact (ite_eq_left he).symm.le
  have h' : ∃ i, T⁻¹ ≤ μ.prob (P i) := by
    by_contra! ha
    have hh := sum_lt_sum_of_nonempty (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
      (fun j _ => ha j)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      ← div_eq_mul_inv] at hh
    have hc := (lt_div_iff₀ ht).mp (h.trans_lt hh)
    linarith
  obtain ⟨i,hi⟩ := h'
  obtain ⟨ν,hν,hp⟩ := restrict ht hi
  exact ⟨ν,i,hν,hp⟩

lemma markov {q : X → ℝ} {ε : ℝ} (he : 0 < ε) (hn : ∀ x, 0 ≤ q x)
    (hq : μ.E q ≤ ε/2) :
    ∃ ν : Law X, Change μ ν (log 2) ∧ ∀ x, 0 < ν x → q x ≤ ε := by
  apply restrict (by norm_num)
  rw [Law.prob_E]
  apply le_of_mul_le_mul_right _ he
  rw [← Law.E_mul_right]
  have h : ε ≤ μ.E (fun x => (if q x ≤ ε then (1:ℝ) else 0)*ε) + μ.E q := by
    rw [← Law.E_add]
    refine μ.le_E_of_forall_le fun x _ => ?_
    split
    · linarith [hn x]
    · linarith
  linarith

lemma simultaneous {I : Type} [Fintype I] (g : I → X → ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (he : ∀ i, μ.E (fun x => g i x ^ 2) ≤ δ^2)
    (hδ : (Fintype.card I : ℝ)*δ^2 ≤ ε^2/2) :
    ∃ ν : Law X, Change μ ν (log 2) ∧ ∀ i x, 0 < ν x → g i x ≤ ε := by
  let q (x : X) := ∑ i, g i x^2
  have h : μ.E q ≤ ε^2/2 := by
    unfold q
    rw [Law.E_sum μ (fun i x => g i x ^ 2)]
    exact ((sum_le_sum fun i (_ : i ∈ univ) => he i).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])).trans hδ
  obtain ⟨ν,hν,hp⟩ := markov (by positivity : 0 < ε^2)
    (fun x => sum_nonneg fun _ _ => sq_nonneg _) h
  refine ⟨ν,hν,fun i x hx => le_of_sq_le_sq ?_ hε.le⟩
  exact (single_le_sum (f := fun j => g j x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans (hp _ hx)

end LogRank.TangentOptimize
