module
public import LogRank.ScaleModel.Near

/-! The many-centered contribution to the residual comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {X I Z V : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V]
  {μ ν : Law X} {R N δ ε t d c r K σ D : ℝ} {a : Allowance} {m : ℕ}
  {z : X → V → ℝ} {f : I → X → Z → ℝ} {B : Matrix V (I → Z) ℝ}

omit [Fintype I] [DecidableEq I] in
lemma subset_single_or_pair (i₀ : I) (s : Finset I) :
    (∃ i, ∀ j, j ≠ i → j ∉ s) ∨ ∃ i ∈ s, ∃ j ∈ s, i ≠ j := by
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    by_cases ht : ∃ j ∈ s, i ≠ j
    · exact Or.inr ⟨i,hi,ht⟩
    · exact Or.inl ⟨i,fun j hj hk => ht ⟨j,hk,hj.symm⟩⟩
  exact Or.inl ⟨i₀,fun j _ hj => hs ⟨j,hj⟩⟩

def TwoSpread (μ : Law X) (f : I → X → Z → ℝ) (σ : ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ Spread μ (f i) σ ∧ Spread μ (f j) σ

omit [Fintype I] [DecidableEq I] in
lemma TwoSpread.other (h : TwoSpread μ f σ) (i : I) :
    ∃ j, i ≠ j ∧ Spread μ (f j) σ := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  by_cases ht : i=a
  · exact ⟨b,ht.symm ▸ hab,hb⟩
  exact ⟨a,ht,ha⟩

lemma many_near (hplan : ManyPlan a m d t R N)
    (hI : Fintype.card I ≤ m) (htwo : TwoBound μ I Z V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D) (hprod' : d⁻¹*d⁻¹ ≤ D)
    (hf : ∀ i, Tested μ K r (f i)) (hsp : TwoSpread μ f σ) (hb : Op B R) :
    ∃ g : Finset I → X → V → ℝ,
      (∀ s, a.Near μ (g s) N δ) ∧ ∀ x, B *ᵥ word f x = ∑ s, g s x := by
  choose y hy ht hz hv hi _hj using fun i => (hf i).split hplan.hd
  let k := fun s : Finset I => fun i => if i ∈ s then f i-y i else y i
  refine ⟨fun s x => B *ᵥ word (k s) x,?_,?_⟩
  · intro s
    have hk (i : I) : Tested μ K r (k s i) := by
      unfold k
      split
      · exact hz i
      · exact ht i
    have hm (i : I) (his : i ∈ s) : Spread μ (k s i) d⁻¹ := by
      rw [show k s i = f i-y i from ite_eq_left his]
      exact hv i
    have other := hsp.other
    obtain ⟨i₀,_⟩ := hsp
    rcases subset_single_or_pair i₀ s with ⟨i,hi'⟩ | ⟨i,hit,j,hjt,hne⟩
    · obtain ⟨j,hne,hj'⟩ := other i
      have hv' : Spread μ (k s j) σ := by
        rw [show k s j = y j from ite_eq_right (hi' j hne.symm)]
        exact hi j σ hs hj'
      apply word_near hplan hI htwo hs hprod hk i j hne hv' _ hb
      intro l hl
      rw [show k s l = y l from ite_eq_right (hi' l hl)]
      exact hy l
    · have hd := inv_nonneg.mpr hplan.hd.le
      have hh := htwo (k s) (fun i => (hk i).bdd) (fun i => (hk i).scalar)
        i j _ _ hne hd hd hprod' (hm i hit) (hm j hjt) B hb
      exact Allowance.Near.of_small hh (hb.nn.trans hplan.hR)
  intro x
  have hh := product_add (fun i => f i x-y i x) (fun i => y i x)
  simp only [sub_add_cancel] at hh
  rw [word,hh,Matrix.mulVec_sum]
  refine sum_congr rfl fun s _ => ?_
  congr 2
  funext i
  simp only [k,ite_apply, Pi.sub_apply]

theorem many_bound (hplan : ManyPlan a m d t R N)
    (hI : Fintype.card I ≤ m) (htwo : TwoBound ν I Z V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D) (hprod' : d⁻¹*d⁻¹ ≤ D)
    (hf : ∀ i, Tested ν K r (f i)) (hsp : TwoSpread ν f σ) (hb : Op B R)
    (ho : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1) (hN : 0 < N) :
    |ν.E (fun x => z x ⬝ᵥ (B *ᵥ word f x))| ≤ 2^Fintype.card I * (N*ε+δ) := by
  obtain ⟨g,hg,he⟩ := many_near hplan hI htwo hs hprod hprod' hf hsp hb
  simp only [he,dotProduct_sum,Law.E_sum_finset]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh := sum_le_sum (s := univ) (fun s _ => ho.near hn hz hN (hg s))
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
    using hh

#print axioms many_bound

end LogRank.ScaleModel
