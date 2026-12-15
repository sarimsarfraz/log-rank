module
public import LogRank.TangentFock.Main
public import LogRank.SongBridge.Singular

/-! Finite-dimensional representations of fields on the support of a probability law. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

/-- A fixed linear representation on the support of a law, with a cost for its dimension. -/
def Width (μ : Law X) (f : X → V → ℝ) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : Matrix V I ℝ) (v : X → I → ℝ),
    (Fintype.card I:ℝ) ≤ r ∧ ∀ x, 0 < μ x → f x = A *ᵥ v x

namespace Width

omit [Fintype V] in
lemma nn (h : Width μ f r) : 0 ≤ r := by
  obtain ⟨_,_,_,_,hr,_⟩ := h
  exact (Nat.cast_nonneg _).trans hr

omit [Fintype V] in
lemma mono (h : Width μ f r) (hr : r ≤ s) : Width μ f s := by
  obtain ⟨I,_,A,v,ha,he⟩ := h
  exact ⟨I,inferInstance,A,v,ha.trans hr,he⟩

omit [Fintype V] in
lemma congr (h : Width μ f r) {f' : X → V → ℝ}
    (he : ∀ x, 0 < μ x → f' x = f x) : Width μ f' r := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  exact ⟨I,inferInstance,A,v,ha,fun x hx => (he x hx).trans (hf x hx)⟩

omit [Fintype V] in
lemma shift (h : Width μ f r) (hs : Shift μ ν c) : Width ν f r := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  exact ⟨I,inferInstance,A,v,ha,fun x hx => hf x (hs.support hx)⟩

omit [Fintype V] in
lemma trivial (f : X → V → ℝ) (hr : 0 ≤ r) (he : ∀ x, 0 < μ x → f x = 0) :
    Width μ f r :=
  ⟨Empty,inferInstance,0,fun _ => 0,by simpa,fun x hx => by simp [he x hx]⟩

omit [Fintype V] in
lemma vanish (h : Width μ f r) (hr : r < 1) (x : X) (hx : 0 < μ x) : f x = 0 := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  have hi : Fintype.card I < 1 := by exact_mod_cast ha.trans_lt hr
  have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
  rw [hf x hx]
  ext
  simp [mulVec_apply,dotProduct]

omit [Fintype W] in
lemma map (h : Width μ f r) (T : Matrix W V ℝ) :
    Width μ (fun x => T *ᵥ f x) r := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  exact ⟨I,inferInstance,T*A,v,ha,fun x hx => by simp only [hf x hx,mulVec_mulVec]⟩

omit [Fintype V] in
lemma scale (h : Width μ f r) (a : ℝ) : Width μ (fun x => a • f x) r := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  exact ⟨I,inferInstance,a • A,v,ha,fun x hx => by simp only [hf x hx,smul_mulVec]⟩

omit [Fintype V] in
lemma add {g : X → V → ℝ} (h : Width μ f r) (k : Width μ g s) :
    Width μ (fun x => f x + g x) (r+s) := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  obtain ⟨J,_,B,w,hb,hg⟩ := k
  refine ⟨I ⊕ J,inferInstance,Matrix.of fun i => Sum.elim (fun j => A i j) (fun k => B i k),
    fun x => Sum.elim (v x) (w x),?_,fun x hx => ?_⟩
  · simpa only [Fintype.card_sum,Nat.cast_add] using add_le_add ha hb
  simp only [hf x hx,hg x hx]
  ext i
  simp [mulVec_apply,dotProduct,Fintype.sum_sum_type]

omit [Fintype V] [Fintype W] in
lemma tensor (h : Width μ f r) (k : Width μ g s) :
    Width μ (fun x => prodVec (f x) (g x)) (r*s) := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  obtain ⟨J,_,B,w,hb,hg⟩ := k
  refine ⟨I × J,inferInstance,A ⊗ₖ B,fun x => prodVec (v x) (w x),?_,
    fun x hx => by simp only [kron_prodVec,hf x hx,hg x hx]⟩
  rw [Fintype.card_prod,Nat.cast_mul]
  exact mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)

omit [Fintype V] in
lemma sum (f : I → X → V → ℝ) (r : I → ℝ) (h : ∀ i, Width μ (f i) (r i)) :
    Width μ (fun x => ∑ i, f i x) (∑ i, r i) := by
  suffices ∀ S : Finset I, Width μ (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, r i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => exact trivial _ (by simp) (fun _ _ => by simp)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Width

end LogRank.TangentSpan
