module
public import LogRank.ScaleModel.Project

/-! Low-dimensional terms obtained by pairing a projected witness with a tested pencil. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X Z V U H I : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  [Fintype I] {μ : Law X} {R P M S t d e : ℝ} {p q : ℕ}
  {A : Coeff p U H Z} {B : Matrix V (RealSpace Z) ℝ} {D : Matrix H I ℂ}
  {s : X → Word U p → ℂ} {g : X → H → ℂ} {y : X → I → ℝ}

lemma Accepted.bound {z : Word U p → ℂ} (h : Accepted A P S z) :
    COp (cslice (canonical A) z) P := by
  obtain ⟨t,v,hd,rfl⟩ := h
  have ht := hd.cap ∅
  rw [show P*S^(∅ : Finset (Fin p)).card = P by simp] at ht
  refine ⟨ht.nn,fun w => ?_⟩
  have he : cslice (canonical A) (cword v) *ᵥ w =
      partialMap A ∅ v *ᵥ pair (cword (v ∘ free ∅)) w := by
    simpa only [partialMap, ite_self] using cslice_subset A ∅ v v w
  rw [cslice_scale,smul_mulVec,he,← smul_mulVec]
  refine (ht.apply _).trans (mul_le_mul_of_nonneg_left ?_ ht.nn)
  rw [cnorm_pair]
  exact mul_le_of_le_one_left (cnorm_nn _) (cword_unit fun _ => hd.unit _)

lemma Expressed.neg {f : X → V → ℝ} (h : Expressed μ p f d e P S) :
    Expressed μ p (-f) d e P S := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using h.smul (-1)

lemma Expressed.sub {f g : X → V → ℝ} (hf : Expressed μ p f d e P S)
    (hg : Expressed μ p g d e P S) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 ≤ P) (hs : 0 ≤ S) :
    Expressed μ p (f-g) (2*d) (2*e) (2*P) (S*2) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg hd he hp hs

lemma expressed_response (h : ∀ x, 0 < μ x → Accepted A P S (s x))
    (ha : Op (canonical A) (P*S^p)) (hb : Op B M) (hD : COp D 2)
    (hp : 0 ≤ P) (hs : 1 ≤ S) (hy : Bdd μ y 1) :
    Expressed μ (p+p) (fun x => response (canonical A) B (s x) (D *ᵥ lift (y x)))
      (p*(2*Fintype.card U)+1) (Fintype.card I) (M*(realFactor p*P*2))
      (slotFactor p*S) :=
  (Accepted.expressed h ha hD hp hs hy).output hb

lemma expressed_mean_response {F : Matrix Z (U × H) ℝ} {z : U → ℂ}
    (ha : COp (cslice F z) P) (hb : Op B M) (hD : COp D 2)
    (hy : Bdd μ y 1) (hd : 1 ≤ d) (S : ℝ) :
    Expressed μ 0 (fun x => response F B z (D *ᵥ lift (y x))) d (Fintype.card I)
      (M*(P*2)) S := by
  apply (Expressed.linear (hb.comp (ha.comp hD).real) hy hd le_rfl S).congr
  intro x _
  rw [← mulVec_mulVec,blockReal_apply,← mulVec_mulVec]
  rfl

def responseWidth (p : ℕ) (d : ℝ) := 2*(p*(2*d)+1+1)
def responseCap (p q : ℕ) (M P : ℝ) := 2*(padFactor q * (M*(realFactor p*P*2)))
def responseSlope (p : ℕ) (S : ℝ) := (slotFactor p*S*2)*2

lemma expressed_centered (h : ∀ x, 0 < μ x → Accepted A P S (s x))
    (ha : Op (canonical A) (P*S^p)) (hb : Op B M) (hD : COp D 2)
    (hp : 0 ≤ P) (hs : 1 ≤ S) (hy : Bdd μ y 1) (hq : p+p ≤ q) :
    Expressed μ q (fun x => response (canonical A) B (s x - cmean μ s) (D *ᵥ lift (y x)))
      (responseWidth p (Fintype.card U)) (2*Fintype.card I) (responseCap p q M P)
      (responseSlope p S) := by
  have hd : 1 ≤ p*(2*(Fintype.card U:ℝ))+1 := le_add_of_nonneg_left (by positivity)
  have hs' := one_le_mul_of_one_le_of_one_le
    ((by norm_num : (1:ℝ) ≤ 2).trans (slotFactor_ge p)) hs
  have hm := cslice_mean_op hp (fun x hx => (h x hx).bound)
  have hu := expressed_response h ha hb hD hp hs hy
  have hv := expressed_mean_response hm hb hD hy hd (slotFactor p*S)
  have hM := hb.nn
  have hr := realFactor_ge p
  have hP : M*(P*2) ≤ M*(realFactor p*P*2) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp hr) (by norm_num)) hM
  have ht := (hv.mono le_rfl le_rfl hP (zero_le_one.trans hs') le_rfl).pad hs'
    (Nat.zero_le q)
  have hr' := padFactor_one q
  apply ((hu.pad hs' hq).sub ht (by positivity) (by positivity)
    (by positivity) (by positivity)).congr
  intro x _
  exact response_left _ _ _ _ _

end LogRank.ScaleModel
