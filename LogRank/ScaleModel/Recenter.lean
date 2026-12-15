module
public import LogRank.ScaleModel.Remainder

/-! Rescaling complex factors to unit real fields after centering. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]
  {f : I → X → Z → ℂ} {μ ν : Law X} {ε c K r B σ R N d t D δ M : ℝ} {m : ℕ}

lemma scalar_constant (μ : Law X) (K r : ℝ) (z : Z → ℝ) :
    Scalar μ K r (fun _ => z) := by
  intro A _ t ht
  simp only [Law.E_const,sub_self,abs_zero,Law.prob,not_lt.mpr ht.le,ite_false,sum_const_zero]
  positivity

omit [Fintype Z] in
lemma mean_smul_real (μ : Law X) (f : X → Z → ℝ) (a : ℝ) :
    mean μ (fun x => a • f x) = a • mean μ f := by
  simp only [mean,smul_sum,smul_comm a]

def scaled (B : ℝ) (u : X → Z → ℂ) (x : X) := B⁻¹ • encode (u x)

lemma CBdd.scaled {u : X → Z → ℂ} (h : CBdd μ u B) (hB : 0 < B) :
    Bdd μ (ScaleModel.scaled B u) 1 := by
  have hh := h.encode.smul B⁻¹
  rw [abs_of_pos (by positivity : 0 < B⁻¹),inv_mul_cancel₀ hB.ne'] at hh
  exact hh

def mixFields (μ : Law X) (B : ℝ) (f : I → X → Z → ℂ) (s : Finset I) (i : I) :=
  if i ∈ s then centered μ (scaled B (f i)) else
    fun _ => (1/4:ℝ) • mean μ (scaled B (f i))

structure Recenter (μ : Law X) (K r σ : ℝ) (f : X → Z → ℝ) : Prop where
  bdd : Bdd μ f 1
  pad : Scalar μ K r (fun x => padVec (f x))
  spread : Spread μ (fun x => f x - mean μ f) σ

omit [Fintype I] in
lemma mixFields_tested (h : ∀ i, Recenter μ K r σ (scaled B (f i))) (s : Finset I) (i : I) :
    Tested μ K r (mixFields μ B f s i) := by
  unfold mixFields
  split
  · exact ⟨centered_unit (h i).bdd,scalar_centered (h i).bdd (h i).pad⟩
  · refine ⟨fun _ _ => ?_,scalar_constant μ K r _⟩
    rw [vnorm_scale,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    linarith only [(h i).bdd.mean]

omit [Fintype I] in
lemma mixFields_two (h : ∀ i, Recenter μ K r σ (scaled B (f i))) (hσ : 0 ≤ σ)
    {s : Finset I} (hs : 2 ≤ s.card) : TwoSpread μ (mixFields μ B f s) σ := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
  refine ⟨i,j,hij,?_,?_⟩
  · simpa only [mixFields,ite_eq_left hi] using centered_spread (h i).spread hσ
  · simpa only [mixFields,ite_eq_left hj] using centered_spread (h j).spread hσ

omit [Fintype Z] [Fintype I] in
lemma mixFields_scale (μ : Law X) (f : I → X → Z → ℂ) (hB : 0 < B)
    (s : Finset I) (i : I) (x : X) :
    (4*B) • mixFields μ B f s i x =
      encode (if i ∈ s then f i x - cmean μ (f i) else cmean μ (f i)) := by
  have hh : 4*B*((1/4)*B⁻¹) = 1 := by field_simp
  have e : scaled B (f i) = fun x => B⁻¹ • encode (f i x) := rfl
  by_cases hi : i ∈ s
  · simp only [mixFields,ite_eq_left hi,centered,e,mean_smul_real,encode_sub,encode_cmean,
      ← smul_sub,smul_smul,hh,one_smul]
  · simp only [mixFields,ite_eq_right hi,e,mean_smul_real,encode_cmean,
      smul_smul,hh,one_smul]

omit [Fintype Z] [DecidableEq I] in
lemma product_smul_all (f : I → Z → ℝ) (a : ℝ) :
    product (fun i => a • f i) = a^Fintype.card I • product f := by
  funext z
  simp only [product,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]

lemma mixFields_encode (μ : Law X) (f : I → X → Z → ℂ) (hB : 0 < B)
    (s : Finset I) (x : X) :
    (4*B)^Fintype.card I • tensorEncode I Z *ᵥ word (mixFields μ B f s) x =
      encode (centeredPart (fun i => cmean μ (f i)) (fun i => f i x) s) := by
  rw [centeredPart,← tensorEncode_apply,← Matrix.mulVec_smul,word,
    ← product_smul_all]
  simp only [mixFields_scale μ f hB]

theorem centeredPart_bound {a : Allowance} {z : X → V → ℝ}
    {L : Matrix V (RealSpace (I → Z)) ℝ}
    (hplan : ManyPlan a m d t R N)
    (hI : Fintype.card I ≤ m) (htwo : TwoBound ν I (RealSpace Z) V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D) (hprod' : d⁻¹*d⁻¹ ≤ D)
    (hf : ∀ i, Recenter ν K r σ (scaled B (f i)))
    (hL : Op L M) (hB : 0 < B) (hR : (4*B)^Fintype.card I*(M*4^Fintype.card I) ≤ R)
    (ho : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1) (hN : 0 < N)
    {s : Finset I} (h : 2 ≤ s.card) :
    |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (centeredPart (fun i => cmean ν (f i))
      (fun i => f i x) s)))| ≤ 2^Fintype.card I*(N*ε+δ) := by
  have hb := ((hL.comp (tensorEncode_op I Z)).scale
    (by positivity : 0 ≤ (4*B)^Fintype.card I)).mono hR
  have hh := many_bound hplan hI htwo hs hprod hprod' (mixFields_tested hf s)
    (mixFields_two hf hs h) hb ho hn hz hN
  simpa only [smul_mulVec,← mulVec_mulVec,← Matrix.mulVec_smul L,
    mixFields_encode ν f hB] using hh

end LogRank.ScaleModel
