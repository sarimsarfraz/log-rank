module
public import LogRank.TangentOptimize.Blocks

/-! External control excludes a fit consisting entirely of frozen groups. -/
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

variable {F : ∀ j, Matrix Y (A j × B j) ℝ} {b : ∀ j, A j → ℝ}
  {L : Index J → ℝ} {H Lstar : ℝ}

lemma External.pairing {F : Matrix Y (P × Z) ℝ} {u : X → Y → ℝ}
    {c : P → ℝ} {v : X → Z → ℝ} {s J H : ℝ}
    (he : External μ u F (s^2/(100*J^2*H^4)))
    (hJ : 0 < J) (hH : 0 < H) (hs : 0 < s)
    (hc : vnorm c ≤ H) (hv : Bdd μ v H) :
    μ.E (fun x => u x ⬝ᵥ (ScaleModel.slice F c *ᵥ v x)) ≤ s/(10*J) := by
  let g (x : X) := (ScaleModel.slice F c)ᵀ *ᵥ u x
  have hr : rms μ g ≤ s/(10*J*H) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rms_sq]
    refine (he c).trans ?_
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vnorm_nn _) hc 2)
      (by positivity : 0 ≤ s^2/(100*J^2*H^4))
    exact hh.trans (by apply le_of_eq; field_simp; ring)
  simp only [mv_dot]
  exact (le_abs_self _).trans ((pair_bound hr (rms_le hH.le hv)).trans
    (by apply le_of_eq; field_simp))

lemma final_impossible {u : X → Y → ℝ} {f : X → Slots A B → ℝ} {s : ℝ}
    (hJ : 2 ≤ J) (hH : 0 < H) (hs : 0 < s)
    (hb : ∀ j, vnorm (b j) ≤ H) (hf : Bdd μ f H)
    (he : ∀ j, External μ u (F j) (s^2/(100*(J:ℝ)^2*H^4)))
    (hlo : ∀ x, 0 < μ x → s/2 ≤ score (u x) (total F 1 b (f x))) :
    False := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have h₁ : s/2 ≤ μ.E (fun x => u x ⬝ᵥ total F 1 b (f x)) :=
    μ.le_E_of_forall_le fun x hx =>
      (hlo _ hx).trans (sub_le_self _ (div_nonneg (dot_nn _) (by norm_num)))
  simp only [final_total,dotProduct_sum,Law.E_sum] at h₁
  have h₂ := h₁.trans (sum_index (by positivity : 0 ≤ s/(10*J)) fun j =>
    (he j).pairing hj hH hs (hb j) fun x hx => op_one (snd_op A B j) (hf _ hx))
  field_simp at h₂
  linarith

end LogRank.TangentOptimize
