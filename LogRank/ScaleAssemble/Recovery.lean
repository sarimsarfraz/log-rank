module
public import LogRank.ScaleAssemble.Complex

/-! Adding the absolute costs and projecting the resulting complex mean. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

variable {f : X → ∀ j, W j → ℂ} {g : X → H → ℂ}
  {y : U → ℝ}

lemma Family.loss (h : Family μ v u w s K a b P Q κ A F G)
    (hν : Change μ ν (K^(b/2))) (hy : ∀ j, (G j).adm y)
    (hf : ∀ x, 0 < ν x → ∀ j, cnorm (f x j) ≤ 1)
    (hg : ∀ x, 0 < ν x → cnorm (g x) ≤ 1)
    (hr : ∀ j, Replaces ν (fun x => complement j (f x) (g x))
      (complement j (avg ν f) (cmean ν g)) (K^(-(b/1024)))) :
    ν.E (fun x => ‖adjusted A (v x) y (f x) (avg ν f) (g x) (cmean ν g) -
      value (subtractor A F) (v x) y (f x) (g x)‖) ≤ Fintype.card J * (19*κ) := by
  simp only [adjusted_eq]
  apply (ν.E_mono fun x _ => norm_sum_le _ _).trans
  rw [Law.E_sum_finset]
  have hj (j : J) := (h j).replace ν hν y (hy j) (fun x => f x j)
    (fun x => complement j (f x) (g x)) (complement j (avg ν f) (cmean ν g))
    (fun x hx => hf x hx j) (comp_unit j hf hg) (hr j)
  apply (sum_le_sum fun j _ => hj j).trans
  rw [sum_const,card_univ,nsmul_eq_mul]

def project (q z : ℂ) : ℝ := (q*z).re

lemma project_le {q : ℂ} (hq : ‖q‖ = 1) (z : ℂ) : project q z ≤ ‖z‖ := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,hq,one_mul]

lemma project_sum (ν : Law X) (q : ℂ) (f : X → ℂ) :
    project q (∑ x, (ν x:ℂ)*f x) = ν.E (fun x => project q (f x)) := by
  simp only [project,Law.E,Finset.mul_sum,Complex.re_sum]
  exact sum_congr rfl fun x _ => by
    rw [mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma avg_large {q : ℂ} (hq : ‖q‖ = 1) {r t : X → ℂ} {d : ℝ} (hd : 0 < d)
    (hr : ∀ x, 0 < ν x → 3*d ≤ project q (r x))
    (hg : ν.E (fun x => ‖t x - r x‖) ≤ d) :
    d < ‖∑ x, (ν x:ℂ)*t x‖ := by
  have hh : 3*d ≤ ν.E (fun x => project q (t x) + ‖t x - r x‖) := by
    conv_lhs => rw [← ν.E_const (3*d)]
    refine ν.E_mono fun x hx => (hr _ hx).trans ?_
    have he := project_le hq (r x - t x)
    rw [project,mul_sub,Complex.sub_re,norm_sub_rev] at he
    unfold project
    linarith only [he]
  rw [Law.E_add] at hh
  apply lt_of_lt_of_le _ (project_le hq _)
  rw [project_sum]
  linarith only [hh,hg,hd]

theorem Family.recover (h : Family μ v u w s K a b P Q κ A F G)
    (hν : Change μ ν (K^(b/2))) (hy : ∀ j, (G j).adm y)
    (hf : ∀ x, 0 < ν x → ∀ j, cnorm (f x j) ≤ 1)
    (hg : ∀ x, 0 < ν x → cnorm (g x) ≤ 1)
    (hr : ∀ j, Replaces ν (fun x => complement j (f x) (g x))
      (complement j (avg ν f) (cmean ν g)) (K^(-(b/1024))))
    {q : ℂ} (hq : ‖q‖ = 1) {d : ℝ} (hd : 0 < d) (hk : Fintype.card J * (19*κ) ≤ d)
    (hv : ∀ x, 0 < ν x → 3*d ≤ project q (value (subtractor A F) (v x) y (f x) (g x))) :
    d < ‖∑ x, (ν x:ℂ) * adjusted A (v x) y (f x) (avg ν f) (g x) (cmean ν g)‖ :=
  avg_large hq hd hv ((h.loss hν hy hf hg hr).trans hk)

end LogRank.ScaleAssemble
