module
public import LogRank.ScaleModel.SteinStable

/-! Moving the selected coordinate to the last position in a tensor test. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel.Scenario.Prepared
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleAffine
open scoped Classical Matrix Kronecker


variable {I Z U V W : Type} [Fintype I] [DecidableEq I] [Fintype Z]
  [Fintype U] [Fintype V] [Fintype W] {p : ℕ} {B P : ℝ}

lemma rest_count (i : I) : Fintype.card (Rest i) + 1 = Fintype.card I := by
  have he : Fintype.card (Rest i) = Fintype.card I-1 :=
    (Fintype.card_subtype_compl (fun j => j = i)).trans (by rw [Fintype.card_subtype_eq])
  have hp := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  omega

def route (U Z V : Type) : ((U × Z) × V) ≃ Z × (U × V) :=
  (Equiv.prodCongr (Equiv.prodComm U Z) (Equiv.refl V)).trans (Equiv.prodAssoc Z U V)

lemma route_apply (u : U → ℝ) (z : Z → ℝ) (v : V → ℝ) :
    push (route U Z V) *ᵥ prodVec (prodVec u z) v = prodVec z (prodVec u v) := by
  funext i
  rw [push_apply]
  change (u i.2.1 * z i.1)*v i.2.2 = z i.1 * (u i.2.1*v i.2.2)
  ring

def selected (i : I) (A : Matrix W (I → Z) ℝ) (L : Coeff p U V Z) (r : ℝ) :
    Matrix W ((Word U p × (Rest i → Z)) × V) ℝ :=
  (A * push (toLast (fun _ => Z) i).symm) *
    (((r • (1 : Mat (Rest i → Z))) ⊗ₖ canonical L) *
      push (route (Word U p) (Rest i → Z) V))

lemma selected_op (i : I) {A : Matrix W (I → Z) ℝ} (ha : Small A)
    {L : Coeff p U V Z} (hl : Op (canonical L) P) (hb : 0 ≤ B) :
    Op (selected i A L B) (B*P) := by
  have hc := ((Op.one (Rest i → Z)).scale hb).mono (mul_one B).le
  exact ((Op.of_small ha).on_right (Op.push (toLast _ i).symm.injective)).on_left
    ((hc.kron hl).on_right (Op.push (route _ _ _).injective))

omit [Fintype W] in
lemma selected_apply (i : I) (A : Matrix W (I → Z) ℝ) (L : Coeff p U V Z) (r : ℝ)
    (u : U → ℝ) (z : (Rest i → Z) → ℝ) (v : V → ℝ) :
    slice (selected i A L r) (prodVec (power p u) z) *ᵥ v =
      (A * push (toLast (fun _ => Z) i).symm) *ᵥ
        prodVec (r • z) (atPower L u *ᵥ v) := by
  have he := canonical_power L u
  unfold atPower at he ⊢
  rw [slice_apply,selected,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,route_apply,
    kron_prodVec,smul_mulVec,one_mulVec,← slice_apply (canonical L),he,mulVec_mulVec]

omit [Fintype W] in
lemma selected_update {X D : Type}
    (F : Fields D V X Z) (f : I → Role D V)
    (i : I) (A : Matrix W (I → Z) ℝ) (v : V → ℝ) (x : X) :
    (A * push (toLast (fun _ => Z) i).symm) *ᵥ
      prodVec (restProd i (fun j => F.eval (f j) x)) (F.L x *ᵥ v) =
      A *ᵥ product (fun k => F.eval (Function.update f i (.fixed v) k) x) := by
  let g := fun k => F.eval (Function.update f i (.fixed v) k) x
  have he : restProd i (fun j => F.eval (f j) x) = restProd i g :=
    restProd_congr i fun j hj => by simp only [g,Function.update_of_ne hj]
  have hi : F.L x *ᵥ v = g i := by simp [g,Fields.eval]
  rw [he,hi,← mulVec_mulVec]
  exact congrArg (A *ᵥ ·) (product_last (T := fun _ => Z) i g)

end LogRank.ScaleModel.Scenario.Prepared
