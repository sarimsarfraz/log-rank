module
public import LogRank.ScaleModel.Stack
public import LogRank.ScaleModel.Regular

/-! Single homogeneous expressions, closed under changes of support and weighted sums. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {X Z V U H : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  {μ ν : Law X} {p q : ℕ} {f g : X → Z → ℝ}
  {d e d' e' P S P' S' c R N L : ℝ}

/-- An expression with one repeated low input and one last input.
Both fields may depend on the label but the coefficient is common to the support. -/
def Expressed (μ : Law X) (p : ℕ) (f : X → Z → ℝ) (d e P S : ℝ) : Prop :=
  ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H)
    (A : Coeff p U H Z) (u : X → U → ℝ) (h : X → H → ℝ),
    (Fintype.card U : ℝ) ≤ d ∧ (Fintype.card H : ℝ) ≤ e ∧
    Bdd μ u 1 ∧ Bdd μ h 1 ∧
    ∀ x, 0 < μ x → Caps A (u x) P S ∧ f x = atPower A (u x) *ᵥ h x

namespace Expressed

lemma congr (h : Expressed μ p f d e P S) (he : ∀ x, 0 < μ x → g x = f x) :
    Expressed μ p g d e P S := by
  obtain ⟨U,H,_,_,A,u,v,hd,hH,hu,hv,h⟩ := h
  exact ⟨U,H,_,_,A,u,v,hd,hH,hu,hv,
    fun x hx => ⟨(h x hx).1,(he x hx).trans (h x hx).2⟩⟩

lemma shift (h : Expressed μ p f d e P S) (hc : Shift μ ν c) :
    Expressed ν p f d e P S := by
  obtain ⟨U,H,_,_,A,u,v,hd,hH,hu,hv,h⟩ := h
  exact ⟨U,H,_,_,A,u,v,hd,hH,hu.shift hc,hv.shift hc,fun x hx => h x (hc.support hx)⟩

lemma mono (h : Expressed μ p f d e P S) (hd : d ≤ d') (he : e ≤ e')
    (hP : P ≤ P') (hs : 0 ≤ S) (hS : S ≤ S') :
    Expressed μ p f d' e' P' S' := by
  obtain ⟨U,H,_,_,A,u,v,hU,hH,hu,hv,h⟩ := h
  exact ⟨U,H,_,_,A,u,v,hU.trans hd,hH.trans he,hu,hv,
    fun x hx => ⟨(h x hx).1.mono hP hs hS,(h x hx).2⟩⟩

lemma bdd (h : Expressed μ p f d e P S) : Bdd μ f P := by
  obtain ⟨U,H,_,_,A,u,v,_,_,_,hv,h⟩ := h
  intro x hx
  rw [(h x hx).2]
  simpa only [mul_one] using (h x hx).1.value.eval (hv x hx)

lemma output (h : Expressed μ p f d e P S) {B : Matrix V Z ℝ} (hb : Op B R) :
    Expressed μ p (fun x => B *ᵥ f x) d e (R*P) S := by
  obtain ⟨U,H,_,_,A,u,v,hU,hH,hu,hv,h⟩ := h
  refine ⟨U,H,_,_,B*A,u,v,hU,hH,hu,hv,fun x hx => ⟨(h x hx).1.output hb,?_⟩⟩
  change B *ᵥ f x = _
  rw [(h x hx).2, atPower_output, mulVec_mulVec]

lemma contract (h : Expressed μ p f d e P S) {B : Matrix V Z ℝ} (hb : Small B) :
    Expressed μ p (fun x => B *ᵥ f x) d e P S := by
  simpa only [one_mul] using h.output (Op.of_small hb)

lemma smul (h : Expressed μ p f d e P S) (r : ℝ) :
    Expressed μ p (r • f) d e (|r| * P) S := by
  obtain ⟨U,H,_,_,A,u,v,hU,hH,hu,hv,h⟩ := h
  refine ⟨U,H,_,_,r • A,u,v,hU,hH,hu,hv,fun x hx => ⟨(h x hx).1.smul r,?_⟩⟩
  rw [Pi.smul_apply, (h x hx).2, atPower_coef_smul, smul_mulVec]

lemma zero (μ : Law X) (p : ℕ) (Z : Type) [Fintype Z] (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 ≤ P) (hs : 0 ≤ S) :
    Expressed μ p (0 : X → Z → ℝ) d e P S := by
  refine ⟨Empty,Empty,inferInstance,inferInstance,0,0,0,by simpa using hd,by simpa using he,?_,?_,?_⟩
  · intro x _
    simp
  · intro x _
    simp
  · intro x _
    refine ⟨fun i hi => ?_,by simp⟩
    rw [jet_eq _ _ hi]
    simp only [atPower, pop, canonical, slice, Matrix.zero_mul, smul_zero]
    exact (Op.zero _ _).mono (by positivity)

lemma linear {A : Matrix Z H ℝ} {v : X → H → ℝ} (ha : Op A P) (hv : Bdd μ v 1)
    (hd : 1 ≤ d) (he : (Fintype.card H:ℝ) ≤ e) (S : ℝ) :
    Expressed μ 0 (fun x => A *ᵥ v x) d e P S := by
  obtain ⟨B,_,hb⟩ := ha.rep_const Unit
  refine ⟨Unit,H,_,_,B,0,v,by simpa using hd,he,fun _ _ => by simp,hv,fun x _ =>
    ⟨?_,by rw [hb]⟩⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
  simp only [pow_zero, mul_one, op_jet_zero_iff, hb]
  exact ha

lemma constant (μ : Law X) {z : Z → ℝ} (hz : vnorm z ≤ P) (hd : 1 ≤ d) (he : 1 ≤ e)
    (S : ℝ) : Expressed μ 0 (fun _ => z) d e P S := by
  let v : Unit → ℝ := fun _ => 1
  have hv : vnorm v ≤ 1 := by simp [v,vnorm,dotProduct]
  have ha := Op.outer hz hv
  rw [mul_one] at ha
  apply (linear (μ := μ) (v := fun _ => v) ha (fun _ _ => hv) hd (by simpa using he) S).congr
  intro x _
  simp [outer_apply,v,dotProduct]

end Expressed


lemma sum_dim {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (hd : 0 ≤ d) (hn : (Fintype.card I:ℝ) ≤ N) (h : ∀ i, (Fintype.card (V i):ℝ) ≤ d) :
    (Fintype.card (Σ i, V i) : ℝ) ≤ N*d := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn hd

lemma Expressed.weighted {I : Type} [Fintype I] {f : I → X → Z → ℝ} {w : I → ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hp : 0 ≤ P) (hs : 0 ≤ S) (hl : 0 < L) (hN : 1 ≤ N)
    (hn : (Fintype.card I:ℝ) ≤ N) (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i ≤ L)
    (hf : ∀ i, Expressed μ p (f i) d e P S) :
    Expressed μ p (fun x => ∑ i, w i • f i x) (N*d) (N*e) (L*P) (S*N) := by
  unfold Expressed at hf
  choose U H hU hH A u g ht using hf
  let v := fun x => joinVec (fun _ => N⁻¹) (fun i => u i x)
  let l := fun x => joinVec (rootWeights w L) (fun i => g i x)
  refine ⟨Σ i, U i,Σ i, H i,inferInstance,inferInstance,combine A w L N,v,l,
    sum_dim hd hn (fun i => (ht i).1), sum_dim he hn (fun i => (ht i).2.1), ?_, ?_, ?_⟩
  · exact fun x hx => joinVec_unit hN hn (fun i => (ht i).2.2.1 x hx)
  · exact fun x hx => joinVec_bound (rootWeights_sum hw hl h)
      (fun i => (ht i).2.2.2.1 x hx) zero_le_one
  · intro x hx
    have hN' := zero_lt_one.trans_le hN
    refine ⟨combine_caps hw hl h hN' hp hs (fun i => ((ht i).2.2.2.2 x hx).1), ?_⟩
    unfold v l
    rw [combine_value _ _ _ hw hl hN']
    exact sum_congr rfl fun i _ => congrArg (w i • ·) ((ht i).2.2.2.2 x hx).2

lemma Expressed.add (hf : Expressed μ p f d e P S) (hg : Expressed μ p g d e P S)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hp : 0 ≤ P) (hs : 0 ≤ S) :
    Expressed μ p (f+g) (2*d) (2*e) (2*P) (S*2) := by
  let a : Bool → X → Z → ℝ := fun b => if b then g else f
  have ha : ∀ b, Expressed μ p (a b) d e P S := by
    intro b
    cases b
    · exact hf
    · exact hg
  have hh := Expressed.weighted (w := fun _ : Bool => 1) hd he hp hs
    (by norm_num : (0:ℝ)<2) (by norm_num : (1:ℝ)≤2)
    (by simp) (by simp) (by norm_num) ha
  exact hh.congr fun x _ => by simp [a, add_comm]

end LogRank.ScaleModel
