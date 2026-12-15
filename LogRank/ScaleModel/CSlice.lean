module
public import LogRank.ScaleModel.ComplexTensor

/-! Complex slices of real coefficients and splits along prescribed slots. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {U H Z V I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V] [Fintype I]
  {R D : ℝ} {p q n : ℕ}

def cslice (A : Matrix Z (U × H) ℝ) (v : U → ℂ) : Matrix Z H ℂ :=
  Matrix.of fun i j => (fun a => (A i (a,j) : ℂ)) ⬝ᵥ v

omit [Fintype Z] [Fintype H] in
lemma cslice_entry (A : Matrix Z (U × H) ℝ) (v : U → ℂ) (i : Z) (j : H) :
    cslice A v i j = (fun a => (A i (a,j) : ℂ)) ⬝ᵥ v := rfl

omit [Fintype Z] in
lemma cslice_apply (A : Matrix Z (U × H) ℝ) (v : U → ℂ) (w : H → ℂ) :
    cslice A v *ᵥ w = opC A (pair v w) := by
  funext i
  simp only [cslice_entry, opC, mulVec_apply, dotProduct, Matrix.row_apply, pair,
    Matrix.map_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype Z] in
lemma cslice_lift (A : Matrix Z (U × H) ℝ) (v : U → ℝ) :
    cslice A (lift v) = (slice A v).map Complex.ofReal := by
  ext i j
  rw [Matrix.map_apply, cslice_entry, slice_entry]
  exact dot_lift _ _

omit [Fintype Z] [Fintype H] in
lemma cslice_scale (A : Matrix Z (U × H) ℝ) (v : U → ℂ) (t : ℂ) :
    cslice A (t • v) = t • cslice A v := by
  ext i j
  rw [cslice_entry, Matrix.smul_apply, cslice_entry, dotProduct_smul]

omit [Fintype Z] [Fintype H] in
lemma cslice_sub (A : Matrix Z (U × H) ℝ) (v w : U → ℂ) :
    cslice A (v-w) = cslice A v - cslice A w := by
  ext i j
  rw [cslice_entry, Matrix.sub_apply, cslice_entry, cslice_entry, dotProduct_sub]

lemma Op.cslice {A : Matrix Z (U × H) ℝ} (h : Op A R) (v : U → ℂ) :
    COp (ScaleModel.cslice A v) (R*cnorm v) := by
  refine ⟨mul_nonneg h.nn (cnorm_nn _),fun w => ?_⟩
  rw [cslice_apply, mul_assoc, ← cnorm_pair]
  exact h.lift.apply _

def cword (v : Fin p → U → ℂ) : Word U p → ℂ := product v

omit [Fintype U] in
lemma cword_apply (v : Fin p → U → ℂ) (x : Word U p) :
    cword v x = ∏ i, v i (x i) := rfl

lemma cword_norm (v : Fin p → U → ℂ) : cnorm (cword v) = ∏ i, cnorm (v i) :=
  cproduct_norm v

lemma cword_unit {v : Fin p → U → ℂ} (h : ∀ i, cnorm (v i) ≤ 1) :
    cnorm (cword v) ≤ 1 := by
  rw [cword_norm]
  simpa only [prod_const_one] using prod_le_prod₀ (s := univ)
    (f := fun i => cnorm (v i)) (g := fun _ => 1)
    (fun _ _ => cnorm_nn _) (fun i _ => h i)

omit [Fintype U] in
lemma cword_perm (v : Fin p → U → ℂ) (σ : Equiv.Perm (Fin p)) (x : Word U p) :
    cword (v ∘ σ) (x ∘ σ) = cword v x :=
  Equiv.prod_comp σ (fun i => v i (x i))

omit [Fintype Z] in
lemma cslice_perm (A : Coeff p U H Z) (v : Fin p → U → ℂ) (σ : Equiv.Perm (Fin p)) :
    cslice (canonical A) (cword (v ∘ σ)) = cslice (canonical A) (cword v) := by
  ext z j
  simp only [cslice_entry, dotProduct]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl U)) _ _ fun x => ?_
  let y := x ∘ σ.symm
  have he : x = y ∘ σ := (funext fun i => by simp [y]).symm
  change _ = (canonical A z (y,j) : ℂ) * cword v y
  conv_lhs => rw [he]
  rw [canonical_perm, cword_perm]

omit [Fintype U] in
lemma cword_append (x : Fin p → U → ℂ) (y : Fin q → U → ℂ) (w : Word U (p+q)) :
    cword (Fin.append x y) w =
      cword x (w ∘ Fin.castAdd q) * cword y (w ∘ Fin.natAdd p) := by
  simp [cword_apply,Fin.prod_univ_add]

omit [Fintype Z] in
lemma pop_cword (A : Coeff (p+q) U H Z) (x : Fin p → U → ℂ) (y : Fin q → U → ℂ) (v : H → ℂ) :
    cslice (pop A (rfl : p+q=p+q)) (cword x) *ᵥ pair (cword y) v =
      cslice A (cword (Fin.append x y)) *ᵥ v := by
  funext i
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type, cslice_entry,
    Finset.sum_mul, pop_entry, pair]
  rw [sum_comm (s := (univ : Finset (Word U q)))]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (appendEquiv U p q) _ _ ?_
  rintro ⟨a,b⟩
  rw [appendEquiv_apply,cword_append]
  have h1 : Fin.append a b ∘ Fin.castAdd q = a := funext fun i => Fin.append_left _ _ _
  have h2 : Fin.append a b ∘ Fin.natAdd p = b := funext fun i => Fin.append_right _ _ _
  rw [h1,h2]
  ring


/-- Ordering of slots with the complement first, followed by the free slots. -/
def slots (s : Finset (Fin p)) : Fin (p-s.card) ⊕ Fin s.card ≃ Fin p :=
  ((Fintype.equivFinOfCardEq (α := {i : Fin p // i ∉ s}) (by
      rw [Fintype.card_subtype]
      rw [show univ.filter (fun i => i ∉ s) = sᶜ by ext i; simp, card_compl, Fintype.card_fin])).symm.sumCongr
    (Fintype.equivFinOfCardEq (α := {i : Fin p // i ∈ s}) (Fintype.card_coe _)).symm).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ s)))

def frozen (s : Finset (Fin p)) (i : Fin (p-s.card)) : Fin p := slots s (.inl i)
def free (s : Finset (Fin p)) (i : Fin s.card) : Fin p := slots s (.inr i)

lemma frozen_notin (s : Finset (Fin p)) (i : Fin (p-s.card)) : frozen s i ∉ s := by
  unfold frozen slots
  exact @Subtype.property _ (fun i => i ∉ s) _

lemma free_mem (s : Finset (Fin p)) (i : Fin s.card) : free s i ∈ s := by
  unfold free slots
  exact Subtype.property _

lemma card_sub (s : Finset (Fin p)) : p - s.card + s.card = p :=
  Nat.sub_add_cancel (by simpa using s.card_le_univ)

omit [Fintype Z] in
lemma pop_cword_perm (A : Coeff n U H Z) (eq : p+q=n) (e : Fin p ⊕ Fin q ≃ Fin n)
    (u : Fin n → U → ℂ) (v : H → ℂ) :
    cslice (pop (canonical A) eq) (cword (fun i => u (e (.inl i)))) *ᵥ
      pair (cword (fun i => u (e (.inr i)))) v = cslice (canonical A) (cword u) *ᵥ v := by
  subst n
  rw [pop_cword]
  let σ : Equiv.Perm (Fin (p+q)) := finSumFinEquiv.symm.trans e
  have he : Fin.append (fun i => u (e (.inl i))) (fun i => u (e (.inr i))) = u ∘ σ := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [σ]
    · simp [σ]
  rw [he, cslice_perm]

omit [Fintype Z] in
lemma cslice_subset (A : Coeff p U H Z) (s : Finset (Fin p))
    (x y : Fin p → U → ℂ) (v : H → ℂ) :
    cslice (canonical A) (cword (fun i => if i ∈ s then y i else x i)) *ᵥ v =
      cslice (pop (canonical A) (card_sub s)) (cword (x ∘ frozen s)) *ᵥ
        pair (cword (y ∘ free s)) v := by
  rw [← pop_cword_perm A (card_sub s) (slots s)]
  have h1 (i : Fin (p-s.card)) : slots s (.inl i) ∉ s := frozen_notin s i
  have h2 (i : Fin s.card) : slots s (.inr i) ∈ s := free_mem s i
  simp only [h1,h2,ite_false,ite_true]
  rfl

end LogRank.ScaleModel
