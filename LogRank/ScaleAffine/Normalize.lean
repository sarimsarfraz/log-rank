module

public import LogRank.ScaleAffine.Valid
public import LogRank.ScaleAffine.Identity

/-!
# Bilinear homogeneity of the two replaced positions
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

variable {D V X Z I J : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {m : ℕ} {B : ℝ}
  {ν : Law X} {H : Fields D V X Z} {guard : Guard D V Z}
  {A : Matrix (J → Z) (I → Z) ℝ} {f : I → Role D V} {g : J → Role D V}

def realPair (ν : Law X) (H : Fields D V X Z)
    (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Role D V) (g : J → Role D V)
    (i : I) (j : J) (x y : V → ℝ) :=
  observed ν H A (update f i (.fixed x)) (update g j (.fixed y))

omit [Fintype X] [Fintype Z] in
lemma scale_word (H : Fields D V X Z) (f : I → Role D V) (i : I) (a : X) (x : V → ℝ) (s : ℝ) :
    product (fun k => H.eval (update f i (.fixed (s • x)) k) a) =
      s • product (fun k => H.eval (update f i (.fixed x) k) a) := by
  funext z
  rw [product,Pi.smul_apply,product,update_prod f (fun t => H.eval t a),
    update_prod f (fun t => H.eval t a)]
  simp only [Fields.eval,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma realPair_scale (ν : Law X) (H : Fields D V X Z)
    (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Role D V) (g : J → Role D V)
    (i : I) (j : J) (x y : V → ℝ) (s t : ℝ) :
    realPair ν H A f g i j (s • x) (t • y) = (s*t) * realPair ν H A f g i j x y := by
  unfold realPair observed
  rw [← Law.E_mul_left]
  refine ν.E_congr fun a _ => ?_
  rw [scale_word,scale_word,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,mul_left_comm,mul_assoc]

lemma normalize (x : V → ℝ) : ∃ u, vnorm u ≤ 1 ∧ vnorm x • u = x := by
  rcases (vnorm_nn x).eq_or_lt with h|h
  · have hx : x = 0 := vnorm_eq_zero.mp h.symm
    subst x
    exact ⟨0,by simp,smul_zero _⟩
  refine ⟨(vnorm x)⁻¹ • x,?_,by rw [smul_smul,mul_inv_cancel₀ h.ne',one_smul]⟩
  rw [vnorm_scale,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

lemma scale_bound {K : (V → ℝ) → (V → ℝ) → ℝ} {c : ℝ}
    (hs : ∀ (x y : V → ℝ) (s t : ℝ), K (s • x) (t • y) = (s*t)*K x y)
    (h : ∀ x y, vnorm x ≤ 1 → vnorm y ≤ 1 → |K x y| ≤ c) (x y : V → ℝ) :
    |K x y| ≤ vnorm x * vnorm y * c := by
  obtain ⟨u,hu,eu⟩ := normalize x
  obtain ⟨v,hv,ev⟩ := normalize y
  have he := hs u v (vnorm x) (vnorm y)
  rw [eu,ev] at he
  have hn := mul_nonneg (vnorm_nn x) (vnorm_nn y)
  rw [he,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h u v hu hv) hn

end LogRank.ScaleAffine
