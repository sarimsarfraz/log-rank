module
public import LogRank.ScaleModel.Difference

/-! Fields obtained by applying a bounded matrix to one power of a packed input. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {I X U V H Z : Type} [Fintype I] [DecidableEq I] [Fintype X]
  [Fintype U] [Fintype V] [Fintype H] [Fintype Z] {T : I → Type} [∀ i, Fintype (T i)]
  {μ ν : Law X} {Y c : ℝ} {a b d e n : ℕ} {g : X → U → ℝ}

def Readable (μ : Law X) (g : X → U → ℝ) (Y : ℝ) (a b : ℕ) (v : X → V → ℝ) : Prop :=
  ∃ A : Matrix V (Word U a) ℝ, Op A (Y^b) ∧ ∀ x, 0 < μ x → A *ᵥ power a (g x) = v x

def sequencePower (I : Type) [Fintype I] (U : Type) (a : ℕ) :
    Word U (Fintype.card I*a) ≃ (I → Word U a) :=
  let e := (Fintype.equivFinOfCardEq (by simp : Fintype.card (I × Fin a) = Fintype.card I*a))
  (e.symm.arrowCongr (Equiv.refl U)).trans (Equiv.curry _ _ _)

lemma sequencePower_apply (I : Type) [Fintype I] [DecidableEq I] (a : ℕ) (u : U → ℝ) :
    push (sequencePower I U a) *ᵥ power (Fintype.card I*a) u =
      ScaleTransfer.product (fun _ : I => power a u) := by
  funext y
  rw [push_apply,power_apply]
  let e := Fintype.equivFinOfCardEq (by simp : Fintype.card (I × Fin a) = Fintype.card I*a)
  have h := Equiv.prod_comp e.symm (fun q : I × Fin a => u (y q.1 q.2))
  rw [Fintype.prod_prod_type] at h
  exact h

namespace Readable
variable {v w : X → V → ℝ} {h : X → H → ℝ}

lemma congr (hv : Readable μ g Y a b v) (he : ∀ x, 0 < μ x → v x = w x) :
    Readable μ g Y a b w := by
  obtain ⟨A,hA,h⟩ := hv
  exact ⟨A,hA,fun x hx => (h x hx).trans (he x hx)⟩

lemma shift (hv : Readable μ g Y a b v) (hn : Shift μ ν c) :
    Readable ν g Y a b v := by
  obtain ⟨A,hA,h⟩ := hv
  exact ⟨A,hA,fun x hx => h x (hn.support hx)⟩

lemma mono (hv : Readable μ g Y a b v) (hY : 1 ≤ Y) (hn : b ≤ n) :
    Readable μ g Y a n v := by
  obtain ⟨A,hA,h⟩ := hv
  exact ⟨A,hA.mono (pow_le_pow_right₀ hY hn),h⟩

lemma output (hv : Readable μ g Y a b v) {A : Matrix Z V ℝ} (ha : Op A (Y^d)) :
    Readable μ g Y a (b+d) (fun x => A *ᵥ v x) := by
  obtain ⟨B,hB,h⟩ := hv
  exact ⟨A*B,(ha.comp hB).mono (by rw [pow_add,mul_comm]),
    fun x hx => by rw [← mulVec_mulVec,h x hx]⟩

lemma contract (hv : Readable μ g Y a b v) {A : Matrix Z V ℝ} (ha : Op A 1) :
    Readable μ g Y a b (fun x => A *ᵥ v x) := hv.output (d := 0) (by simpa using ha)

lemma scale (hv : Readable μ g Y a b v) {c : ℝ} (hc : |c| ≤ 1) :
    Readable μ g Y a b (fun x => c • v x) := by
  obtain ⟨A,hA,h⟩ := hv
  exact ⟨c • A,(hA.smul c).mono (mul_le_of_le_one_left hA.nn hc),
    fun x hx => by rw [smul_mulVec,h x hx]⟩

lemma direct {A : Matrix V U ℝ} (ha : Op A Y) (hg : ∀ x, 0 < μ x → A *ᵥ g x = v x) :
    Readable μ g Y 1 1 v := by
  let e := Equiv.funUnique (Fin 1) U
  refine ⟨A*push e,by simpa only [pow_one] using ha.on_right (Op.push e.injective),?_⟩
  intro x hx
  rw [← mulVec_mulVec,← hg x hx]
  congr 1
  funext z
  rw [push_apply,power_apply,Fintype.prod_unique]
  rfl

lemma power (hv : Readable μ g Y a b v) (p : ℕ) :
    Readable μ g Y (p*a) (p*b) (fun x => ScaleModel.power p (v x)) := by
  obtain ⟨A,hA,h⟩ := hv
  have he : Fintype.card (Fin p)*a = p*a := by simp
  rw [← he]
  refine ⟨tensorMap (fun _ : Fin p => A) * push (sequencePower (Fin p) U a),
    ((hA.tensorPow p).on_right (Op.push (sequencePower _ _ _).injective)).mono
      (by rw [mul_comm,pow_mul]),?_⟩
  intro x hx
  rw [← mulVec_mulVec,sequencePower_apply,tensorMap_apply]
  simp only [h x hx]
  rfl

lemma product {f : ∀ i, X → T i → ℝ} (hv : ∀ i, Readable μ g Y a b (f i)) :
    Readable μ g Y (Fintype.card I*a) (Fintype.card I*b)
      (fun x => ScaleTransfer.product (fun i => f i x)) := by
  unfold Readable at hv
  choose A hA h using hv
  have hb := Op.product (a := fun _ => Y^b) hA
  rw [prod_const,card_univ,← pow_mul,mul_comm b] at hb
  refine ⟨tensorMap A * push (sequencePower I U a),
    hb.on_right (Op.push (sequencePower _ _ _).injective),?_⟩
  intro x hx
  rw [← mulVec_mulVec,sequencePower_apply,tensorMap_apply]
  simp only [h _ x hx]

lemma pair (hv : Readable μ g Y a b v) (hh : Readable μ g Y d e h) :
    Readable μ g Y (a+d) (b+e) (fun x => prodVec (v x) (h x)) := by
  obtain ⟨A,hA,hv'⟩ := hv
  obtain ⟨B,hB,hh'⟩ := hh
  let f := (appendEquiv U a d).symm
  have he (x : X) : push f *ᵥ ScaleModel.power (a+d) (g x) =
      prodVec (ScaleModel.power a (g x)) (ScaleModel.power d (g x)) := by
    funext z
    rw [push_apply,power_apply,prodVec,power_apply,power_apply]
    change (∏ i, g x (appendEquiv U a d z i)) = _
    rw [appendEquiv_apply,Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  refine ⟨(A ⊗ₖ B)*push f,
    ((hA.kron hB).on_right (Op.push f.injective)).mono (by rw [pow_add]),?_⟩
  exact fun x hx => by rw [← mulVec_mulVec,he,kron_prodVec,hv' x hx,hh' x hx]

end Readable
end LogRank.ScaleModel
