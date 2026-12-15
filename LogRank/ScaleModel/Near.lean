module
public import LogRank.ScaleModel.PartialWord

/-! Uniform tests for products with at most one exceptional low position. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {X I Z V : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V]
  {μ ν : Law X} {R N δ ε t d c r K σ D : ℝ} {a : Allowance}
  {z g : X → V → ℝ} {f : I → X → Z → ℝ} {B : Matrix V (I → Z) ℝ}

def Allowance.Near (a : Allowance) (μ : Law X) (g : X → V → ℝ) (N δ : ℝ) : Prop :=
  ∃ f, Expressed μ a.q f a.d a.e (N*a.P) a.S ∧ Bdd μ f N ∧
    μ.E (fun x => vnorm (g x - f x)) ≤ δ

lemma Allowance.Near.of_small (h : μ.E (fun x => vnorm (g x)) ≤ δ)
    (hn : 0 ≤ N) : a.Near μ g N δ := by
  refine ⟨0, Expressed.zero _ _ _ (zero_le_one.trans a.hd) (zero_le_one.trans a.he)
    (mul_nonneg hn (zero_le_one.trans a.hP)) (zero_le_one.trans a.hS),?_,?_⟩
  · exact fun x _ => by simpa using hn
  · simpa only [Pi.zero_apply,sub_zero] using h

lemma Allowance.Orthogonal.near (h : a.Orthogonal μ z c ε) (hn : Shift μ ν c)
    (hz : Bdd ν z 1) (hN : 0 < N) (hg : a.Near ν g N δ) :
    |ν.E (fun x => z x ⬝ᵥ g x)| ≤ N*ε+δ := by
  obtain ⟨f,hf,hb,he⟩ := hg
  exact h.approx hn hz hf hb he hN le_rfl le_rfl le_rfl le_rfl (zero_le_one.trans a.hS) le_rfl

lemma word_bdd (hf : ∀ i, Bdd μ (f i) 1) : Bdd μ (word f) 1 :=
  fun x hx => product_unit (fun i => hf i x hx)

lemma word_apply_bdd (hf : ∀ i, Bdd μ (f i) 1) (hb : Op B R) :
    Bdd μ (fun x => B *ᵥ word f x) R := by
  intro x hx
  simpa only [mul_one] using hb.eval (word_bdd hf x hx)

omit [Fintype I] in
lemma test_update (hf : ∀ i, Tested μ K r (f i)) (i : I) {g : X → Z → ℝ}
    (hg : Tested μ K r g) (j : I) :
    Tested μ K r (Function.update f i g j) := by
  by_cases he : j=i
  · rw [he,Function.update_self]; exact hg
  · rw [Function.update_of_ne he]; exact hf _

/-- Parameters for the last spectral split. -/
structure ManyPlan (a : Allowance) (m : ℕ) (d t R N : ℝ) : Prop where
  low : m*d+1 ≤ a.d
  high : t ≤ a.e
  degree : m ≤ a.q
  cap : productCap m a.q m R ≤ N*a.P
  slope : 2 ≤ a.S
  hd : 0 < d
  ht : 0 < t
  hm : 1 ≤ m
  hR : R ≤ N

lemma word_near {m : ℕ} (hplan : ManyPlan a m d t R N)
    (hI : Fintype.card I ≤ m)
    (htwo : TwoBound μ I Z V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D)
    (hf : ∀ i, Tested μ K r (f i)) (i j : I) (hne : i ≠ j)
    (hj : Spread μ (f j) σ) (hred : ∀ k, k ≠ i → Reduced μ (f k) d)
    (hb : Op B R) : a.Near μ (fun x => B *ᵥ word f x) N δ := by
  obtain ⟨y,hy,ht,hz,hv,_,_⟩ := (hf i).split hplan.ht
  let v := Function.update f i y
  let w := Function.update f i (f i - y)
  have hv' : ∀ k, Tested μ K r (v k) := test_update hf i ht
  have hw' : ∀ k, Tested μ K r (w k) := test_update hf i hz
  have hiw : Spread μ (w i) t⁻¹ := by simpa only [w,Function.update_self] using hv
  have hjw : Spread μ (w j) σ := by simpa only [w,Function.update_of_ne hne.symm] using hj
  have hsmall := htwo w (fun k => (hw' k).bdd) (fun k => (hw' k).scalar)
    i j _ _ hne (inv_nonneg.mpr hplan.ht.le) hs hprod hiw hjw B hb
  have hv0 (k : I) (hk : k ≠ i) : Reduced μ (v k) d := by
    rw [show v k = f k from Function.update_of_ne hk _ _]
    exact hred k hk
  have hv1 : Reduced μ (v i) t := by simpa only [v,Function.update_self] using hy
  have he := expressed_one_large i hv0 hv1 hb hplan.hd.le
    (by exact_mod_cast hplan.hm : (1:ℝ) ≤ m) (by exact_mod_cast hI) hI hplan.degree
  refine ⟨fun x => B *ᵥ word v x,
    he.mono hplan.low hplan.high hplan.cap (by norm_num) hplan.slope,
    (word_apply_bdd (fun k => (hv' k).bdd) hb).mono hplan.hR,?_⟩
  simp only [← Matrix.mulVec_sub,v,word_sub]
  exact hsmall

end LogRank.ScaleModel
