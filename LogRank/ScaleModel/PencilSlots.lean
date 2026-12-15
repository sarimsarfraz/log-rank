module
public import LogRank.ScaleModel.PencilGauge

/-! Testing a partial coefficient while keeping the whole tensor as a linear input. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {U V H Z : Type} [Fintype U] [Fintype V] [Fintype H] [Fintype Z]
  {p : ℕ} {A : Coeff p U H Z} {u : U → ℝ} {R P S : ℝ}

omit [Fintype V] in
lemma opC_push (e : U ≃ V) (u : U → ℂ) (v : V) :
    opC (push e) u v = u (e.symm v) := by
  simp [opC, mulVec_apply,dotProduct,push,← e.eq_symm_apply,apply_ite Complex.ofReal]

def splitWord (U : Type) (s : Finset (Fin p)) :
    Word U p ≃ Word U s.card × Word U (p-s.card) :=
  (Equiv.arrowCongr (slots s).symm (Equiv.refl U)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _))

def splitRight (U V : Type) (s : Finset (Fin p)) :
    Word U p × V ≃ Word U s.card × (Word U (p-s.card) × V) :=
  ((splitWord U s).prodCongr (Equiv.refl V)).trans (Equiv.prodAssoc _ _ _)

omit [Fintype U] [Fintype V] in
lemma splitRight_apply (s : Finset (Fin p)) (w : Word U p) (v : V) :
    splitRight U V s (w,v) = (w ∘ free s,w ∘ frozen s,v) := rfl

omit [Fintype U] in
lemma cword_split (s : Finset (Fin p)) (x : Fin p → U → ℂ) (w : Word U p) :
    cword x w = cword (x ∘ free s) (w ∘ free s) *
      cword (x ∘ frozen s) (w ∘ frozen s) := by
  rw [cword_apply, ← Equiv.prod_comp (slots s), Fintype.prod_sum_type, mul_comm]
  rfl

lemma splitRight_value (s : Finset (Fin p)) (x : Fin p → U → ℂ) (v : V → ℂ) :
    opC (push (splitRight U V s)) (pair (cword x) v) =
      pair (cword (x ∘ free s)) (pair (cword (x ∘ frozen s)) v) := by
  funext z
  obtain ⟨⟨w,j⟩,rfl⟩ := (splitRight U V s).surjective z
  rw [opC_push, Equiv.symm_apply_apply, splitRight_apply]
  change cword x w * v j = _
  rw [cword_split s x, mul_assoc]
  rfl

/-- The partial map with its unused low slots sent to the output. -/
def slotPencil (A : Coeff p U H Z) (s : Finset (Fin p)) :
    Matrix (Word U s.card × Z) (Word U p × (Word U s.card × H)) ℝ :=
  ((1 : Mat (Word U s.card)) ⊗ₖ pop (ScaleModel.canonical A) (card_sub s)) *
    push (splitRight U (Word U s.card × H) s)

lemma slotPencil_bound (h : Op (canonical A) R) (s : Finset (Fin p)) :
    Op (slotPencil A s) R := by
  unfold slotPencil
  apply Op.on_right _ (Op.push (splitRight _ _ _).injective)
  simpa only [one_mul] using (Op.one (Word U s.card)).kron (h.pop (card_sub s))

omit [Fintype Z] in
lemma slotPencil_apply (A : Coeff p U H Z) (s : Finset (Fin p))
    (x : Fin p → U → ℂ) (v : Word U s.card × H → ℂ) :
    cslice (slotPencil A s) (cword x) *ᵥ v =
      pair (cword (x ∘ free s)) (partialMap A s x *ᵥ v) := by
  rw [slotPencil, cslice_apply,opC_mul,splitRight_value,opC_kron,opC_one,partialMap,cslice_apply]

lemma slotPencil_scaled (A : Coeff p U H Z) (s : Finset (Fin p))
    (x : Fin p → U → ℂ) (v : Word U s.card × H → ℂ) (c : ℂ) :
    cnorm (cslice (slotPencil A s) (c • cword x) *ᵥ v) =
      cnorm (cword (x ∘ free s)) * cnorm ((c • partialMap A s x) *ᵥ v) := by
  rw [cslice_scale,smul_mulVec,slotPencil_apply,cnorm_smul,cnorm_pair,
    smul_mulVec,cnorm_smul,mul_left_comm]

lemma Op.unscale {A : Matrix Z U ℝ} {t : ℝ} (h : Op (t • A) R) (ht : 1 ≤ t) : Op A R := by
  refine ⟨h.nn,fun v => ?_⟩
  have hv := h.apply v
  rw [smul_mulVec, vnorm_scale, abs_of_nonneg (zero_le_one.trans ht)] at hv
  exact (le_mul_of_one_le_left (vnorm_nn _) ht).trans hv

lemma Caps.slot (h : Caps A u P S) (s : Finset (Fin p)) :
    Op (atPower (pop (ScaleModel.canonical A) (card_sub s)) u) (P*S^s.card) := by
  have hs : s.card ≤ p := by simpa using s.card_le_univ
  have hh := h s.card hs
  rw [jet_eq _ _ hs] at hh
  exact hh.unscale (by exact_mod_cast Nat.choose_pos hs)

lemma Caps.slotPencil (h : Caps A u P S) (hu : vnorm u ≤ 1) (s : Finset (Fin p)) :
    Op (slice (ScaleModel.slotPencil A s) (power p u)) (P*S^s.card) := by
  apply gauge_real_op
  rw [← cslice_lift,lift_power]
  refine ⟨(h.slot s).nn,fun v => ?_⟩
  rw [slotPencil_apply, cnorm_pair]
  refine le_trans (mul_le_of_le_one_left (cnorm_nn _)
    (cword_unit fun _ => by simpa only [Function.comp_apply, cnorm_lift] using hu)) ?_
  have he : partialMap A s (fun _ => lift u) =
      (atPower (pop (ScaleModel.canonical A) (card_sub s)) u).map Complex.ofReal := by
    rw [atPower, ← cslice_lift, lift_power]
    rfl
  rw [he]
  exact (h.slot s).lift.apply _

lemma slotPencil_recover {s : Finset (Fin p)} {c : ℂ} {x : Fin p → U → ℂ}
    (h : COp (cslice (slotPencil A s) (c • cword x)) R)
    (hx : ∀ i, cnorm (x i) = 1) : COp (c • partialMap A s x) R := by
  refine ⟨h.nn, fun v => ?_⟩
  have hv := h.apply v
  simpa only [slotPencil_scaled,cword_norm,Function.comp_apply,hx,prod_const_one,one_mul] using hv

end LogRank.ScaleModel
