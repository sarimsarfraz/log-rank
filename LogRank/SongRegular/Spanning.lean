module

public import LogRank.SongRegular.Stationary
public import LogRank.PowersRegular.Gram

/-!
# Completion by integer rows and the volume lower bound
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Adaptive
open Entropy Entropy.Law PowersEntropy Matrix Finset Real Gram
open scoped Classical Matrix ComplexOrder

variable {X α ι : Type} [Fintype X] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {a : X → α → ℝ} {p₀ p q : Law X} {R T : Mat α} {ε V : ℝ}

open Module Submodule

def IntegralRow (v : α → ℝ) : Prop :=
  ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1

/-- Real rows are inside the ellipsoid. Integer completion rows can have twice the
radius. They prevent volume from being lost as the active rows lose rank. -/
def interior (R : Mat α) : Set (α → ℝ) :=
  {v | IntegralRow v ∧ ∀ z, (v ⬝ᵥ z)^2 ≤ quad R z}

def exterior (R : Mat α) : Set (α → ℝ) :=
  {v | IntegralRow v ∧ ∀ z, (v ⬝ᵥ z)^2 ≤ 4 * quad R z}

structure Cover (a : X → α → ℝ) (p : Law X) (R : Mat α) : Prop where
  pd : R.PosDef
  rows : ∀ x, 0 < p x → a x ∈ interior R
  full : span ℝ (exterior R) = ⊤

omit [DecidableEq α] in
lemma Cover.restrict (h : Cover a p R) (hq : q.AC p) : Cover a q R :=
  ⟨h.pd,fun x hx => h.rows x (hq x hx),h.full⟩

omit [DecidableEq α] in
lemma in_exterior {v : α → ℝ} (h : v ∈ interior R) : v ∈ exterior R :=
  ⟨h.1,fun z => by linarith only [h.2 z,sq_nonneg (v ⬝ᵥ z)]⟩

/-- Select an integer basis from the outer ellipsoid. First select vectors
from the inner ellipsoid, so the additional ones can be annihilated while
preserving all active rows. -/
lemma Cover.projection (h : Cover a p R) :
    ∃ (b : Basis α ℝ (α → ℝ)) (U : Mat α),
      (∀ x, 0 < p x → U *ᵥ a x = a x) ∧
      (∀ i, b i ∈ exterior R ∧ (b i ∈ interior R ∨ U *ᵥ b i = 0)) := by
  let e := linearIndepOn_empty ℝ (id : (α → ℝ) → (α → ℝ))
  let s := e.extend (Set.empty_subset (interior R))
  have hs : LinearIndepOn ℝ id s := e.linearIndepOn_extend _
  have hsR : s ⊆ interior R := e.extend_subset _
  have hst : s ⊆ exterior R := fun _ hv => in_exterior (hsR hv)
  let b₀ := Basis.extendLe hs hst h.full.ge
  let b := b₀.reindex (b₀.indexEquiv (Pi.basisFun ℝ α))
  have hb : Set.range b = hs.extend hst := by
    rw [show b = b₀.reindex _ from rfl,Basis.range_reindex]
    exact Basis.range_extendLe _ _ _
  let f := b.constr ℝ (fun i => if b i ∈ interior R then b i else 0)
  have hf (i) : f (b i) = if b i ∈ interior R then b i else 0 := b.constr_basis _ _ _
  refine ⟨b,LinearMap.toMatrix' f,?_,?_⟩
  · intro x hx
    rw [LinearMap.toMatrix'_mulVec]
    have hm : a x ∈ span ℝ s := by
      rw [show s = e.extend _ from rfl,e.span_extend_eq_span]
      exact subset_span (h.rows x hx)
    generalize a x = v at hm ⊢
    induction hm using span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := show v ∈ Set.range b by rw [hb]; exact hs.subset_extend hst hv
      rw [hf,ite_eq_left (hsR hv)]
    | zero => exact map_zero f
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | smul t x _ hx => rw [map_smul,hx]
  · intro i
    refine ⟨hs.extend_subset hst (by rw [← hb]; exact Set.mem_range_self _),?_⟩
    by_cases hi : b i ∈ interior R
    · exact Or.inl hi
    exact Or.inr (by rw [LinearMap.toMatrix'_mulVec,hf,ite_eq_right hi])

lemma initial_cover (a : X → α → ℝ) (p : Law X) (ha : ∀ x, IntegralRow (a x))
    {N : ℝ} (hN : 0 < N) (hd : (Fintype.card α : ℝ) ≤ N) :
    Cover a p (N • 1) := by
  have hv (v : α → ℝ) (h : IntegralRow v) : v ∈ interior (N • 1) := by
    refine ⟨h,fun z => ?_⟩
    have hs : v ⬝ᵥ v ≤ N := by
      rw [dot_sq]
      refine (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans ?_
      · rcases h i with hi|hi|hi <;> rw [hi] <;> norm_num
      simpa using hd
    rw [quad_smul,quad_one]
    exact (dot_cs v z).trans (mul_le_mul_of_nonneg_right hs (dot_nn _))
  refine ⟨PosDef.one.smul hN,fun x _ => hv _ (ha x),eq_top_iff.mpr ?_⟩
  rw [← (Pi.basisFun ℝ α).span_eq]
  refine span_mono fun v ⟨i,hi⟩ => in_exterior (hv _ ?_)
  rw [← hi,Pi.basisFun_apply]
  intro j
  by_cases h : j = i <;> simp [h]

lemma logdet_smul (hR : R.PosDef) {t : ℝ} (ht : 0 < t) :
    log (t • R).det = Fintype.card α * log t + log R.det := by
  rw [det_smul,log_mul (pow_pos ht _).ne' hR.det_pos.ne',log_pow]

/-- A full-rank integer Gram determinant is at least one. The outer
ellipsoid contains a spanning set, hence cannot have arbitrarily small volume. -/
lemma Cover.volume (h : Cover a p R) {N : ℝ} (hN : 0 < N) (hd : (Fintype.card α : ℝ) ≤ N) :
    -(Fintype.card α : ℝ) * log (4*N) ≤ log R.det := by
  obtain ⟨b,_,_,hb⟩ := h.projection
  let A : Mat α := Matrix.of b
  have hdet : 1 ≤ (Aᵀ*A).det := by
    rw [det_mul,mul_comm,← det_mul]
    exact PowersRegular.gram_one (A := A) b.linearIndependent (fun i => (hb i).1.1)
  have hpos := (gram_psd A).posDef_iff_det_ne_zero.mpr (show (Aᵀ*A).det ≠ 0 by linarith)
  have hdom : Dom (Aᵀ * A) ((4*N) • R) := by
    intro z
    rw [quad_gram,dot_sq,quad_smul]
    refine (sum_le_sum (g := fun _ => 4 * quad R z) fun i _ => (hb i).1.2 z).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hd (quad_nonneg h.pd.posSemidef z)]
  have ht : 0 < 4*N := by positivity
  have hS := h.pd.smul ht
  have hle := PowersRegular.logdet_mono hpos hS
    (hdom.psd (symm_of_psd hpos.posSemidef) (symm_of_psd hS.posSemidef))
  rw [logdet_smul h.pd ht] at hle
  linarith only [log_nonneg hdet,hle]

lemma Cover.lower (h : Cover a p R) (hε : 0 < ε) (hV : 0 < V) (hac : p.AC p₀)
    {N : ℝ} (hN : 0 < N) (hd : (Fintype.card α : ℝ) ≤ N) :
    (Fintype.card α : ℝ) * (log ε - log (4*N)) ≤ log (cov a p ε R).det ∧
    (Fintype.card α : ℝ) * (log ε - log (4*N)) ≤ cost a p₀ p ε V R := by
  have hdet := PowersRegular.logdet_mono (h.pd.smul hε) (cov_pd a p h.pd hε)
    (by rw [cov,add_sub_cancel_left]; exact second_psd _ _)
  rw [logdet_smul h.pd hε] at hdet
  have he : (Fintype.card α : ℝ) * (log ε - log (4*N)) ≤ log (cov a p ε R).det := by
    linarith only [hdet,h.volume hN hd]
  exact ⟨he,he.trans (le_add_of_nonneg_left (mul_nonneg hV.le (KL_nonneg hac)))⟩

end LogRank.SongZhang.Adaptive
