module
public import LogRank.TangentFactor.LowProduct

/-!
# Selecting one factor by its surviving score
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U : Type} [Fintype X] [Fintype U] {j : ℕ} {W : Fin j → Type}
    [∀ i, Fintype (W i)] {F : Matrix (∀ i, W i) U ℝ}
    {δ ω w d : ℝ} {μ : Law X} {b : ∀ i, X → W i → ℝ} {a : X → U → ℝ}

lemma choose_score (z : X → ℝ) (t : Fin j → X → ℝ)
    (hw : 0 ≤ w) (hsize : w/4 + j*δ + j*(d+d) < w)
    (hz : μ.E (fun x => (z x)^2) ≤ (w/4)^2)
    (ht : ∀ x, 0 < μ x → w ≤ z x + j*δ + ∑ i, t i x) :
    ∃ i, d+d ≤ μ.E (t i) := by
  have he := μ.le_E_of_forall_le ht
  rw [Law.E_add,Law.E_add,Law.E_const,Law.E_sum μ t] at he
  have hu := le_of_sq_le_sq ((E_square μ z).trans hz) (by positivity : 0 ≤ w/4)
  by_contra! h
  have hb := sum_le_sum (s := univ) (fun i _ => (h i).le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  linarith only [he,hb,hu,hsize]

lemma choose_factor (q : ∀ i, Thin (face F i) δ)
    (c : ∀ i, Bands μ ((q i).image (b i)) ω)
    (hd : 0 < d) (hF : Small F) (ha : Bdd μ a 1) (hb : ∀ i, Bdd μ (b i) 1)
    (hw : 0 ≤ w) (hsize : w/4 + j*δ + j*(d+d) < w)
    (hz : μ.E (fun x => vnorm (Fᵀ *ᵥ product (fun i => (q i).weak (c i) x))^2) ≤ (w/4)^2)
    (ht : ∀ x, 0 < μ x → w ≤ |(F *ᵥ a x) ⬝ᵥ product (fun i => b i x)|) :
    ∃ i, ∃ ρ : Law X, Shift μ ρ (log (1/d)) ∧
      ∀ x, 0 < ρ x → d ≤ (q i).score (c i) a x := by
  have tri (a b : ℝ) : |a| ≤ |b| + |a-b| :=
    (show |a| = |b + (a-b)| by congr 1; ring).trans_le (abs_add_le _ _)
  let u := fun x i => (q i).weak (c i) x
  let z := fun x => vnorm (Fᵀ *ᵥ product (u x))
  let t := fun i => (q i).score (c i) a
  have h (x : X) (hx : 0 < μ x) : w ≤ z x + j*δ + ∑ i, t i x := by
    have hp := (telescope F (a x) (b := fun i => b i x) (c := u x)
      (fun i => hb i x hx) (fun i => (q i).weak_bound (c i) (hb i) x hx)).trans
      (sum_le_sum fun i _ => (q i).lost_score (c i) ha (hb i) x hx)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
    have hu : |(F *ᵥ a x) ⬝ᵥ product (u x)| ≤ z x := by
      rw [dotProduct_comm, mv_dot]
      exact (dot_bound _ _).trans (mul_le_of_le_one_right (vnorm_nn _) (ha x hx))
    rw [add_assoc]
    exact (ht x hx).trans ((tri _ _).trans (add_le_add hu hp))
  obtain ⟨i,hi⟩ := choose_score z t hw hsize hz h
  refine ⟨i,Shift.of_gap μ (t i) hd zero_lt_one hi (fun x hx => ?_)⟩
  exact ((q i).score_le (c i) (face_small hF i) ha (hb i) x hx).trans
    (le_add_of_nonneg_left hd.le)

end LogRank.TangentArity.Prune

