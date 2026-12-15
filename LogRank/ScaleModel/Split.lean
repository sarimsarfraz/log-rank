module
public import LogRank.ScaleModel.Power

/-! Grouping a fixed block and a free block of a symmetric tensor. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z V : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  {p q n : ℕ} {R : ℝ}

def popEquiv (U H : Type) (eq : p+q=n) :
    (Word U p × (Word U q × H)) ≃ Word U n × H := by
  subst n
  exact (Equiv.prodAssoc _ _ _).symm.trans ((appendEquiv U p q).prodCongr (Equiv.refl H))

omit [Fintype U] [Fintype H] in
lemma popEquiv_rfl (x : Word U p) (y : Word U q) (h : H) :
    popEquiv U H (rfl : p+q=p+q) (x,y,h) = (Fin.append x y,h) :=
  Prod.ext (appendEquiv_apply x y) rfl

def pop (A : Coeff n U H Z) (eq : p+q=n) :
    Coeff p U (Word U q × H) Z := A * push (popEquiv U H eq)

def pack (A : Coeff p U (Word U q × H) Z) (eq : p+q=n) :
    Coeff n U H Z := A * (push (popEquiv U H eq))ᵀ

lemma Op.pop {A : Coeff n U H Z} (h : Op A R) (eq : p+q=n) :
    Op (ScaleModel.pop A eq) R := h.on_right (Op.push (popEquiv U H eq).injective)

lemma Op.pack {A : Coeff p U (Word U q × H) Z} (h : Op A R) (eq : p+q=n) :
    Op (ScaleModel.pack A eq) R := h.on_right (Op.push (popEquiv U H eq).injective).transpose

omit [Fintype Z] in
lemma pop_entry (A : Coeff (p+q) U H Z) (z : Z) (x : Word U p) (y : Word U q) (h : H) :
    pop A (rfl : p+q=p+q) z (x,y,h) = A z (Fin.append x y,h) := by
  rw [pop, mul_push_apply, popEquiv_rfl]

omit [Fintype Z] in
lemma pop_append (A : Coeff (p+q) U H Z) (x : Fin p → U → ℝ) (y : Fin q → U → ℝ) :
    slice (slice (pop A (rfl : p+q=p+q)) (pureTensor x)) (pureTensor y) =
      slice A (pureTensor (Fin.append x y)) := by
  ext z h
  simp only [slice_entry, dotProduct, pop_entry, Finset.sum_mul]
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (appendEquiv U p q) _ _ ?_
  rintro ⟨i,j⟩
  rw [appendEquiv_apply, pureTensor_append, mul_assoc]
  congr 3
  · exact funext fun t => (Fin.append_left _ _ t).symm
  · exact funext fun t => (Fin.append_right _ _ t).symm

omit [Fintype Z] in
lemma pop_power (A : Coeff n U H Z) (eq : p+q=n) (x : U → ℝ) :
    atPower (atPower (pop A eq) x) x = atPower A x := by
  subst n
  have h : Fin.append (fun _ : Fin p => x) (fun _ : Fin q => x) = fun _ => x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  simpa only [atPower, power, h] using pop_append A (fun _ : Fin p => x) (fun _ : Fin q => x)

omit [Fintype Z] in
lemma pop_pack (A : Coeff p U (Word U q × H) Z) (eq : p+q=n) :
    pop (pack A eq) eq = A := by
  rw [pop, pack, Matrix.mul_assoc, push_gram (popEquiv U H eq).injective, Matrix.mul_one]

omit [Fintype Z] in
lemma pack_power (A : Coeff p U (Word U q × H) Z) (eq : p+q=n) (x : U → ℝ) :
    atPower (pack A eq) x = atPower (atPower A x) x := by
  rw [← pop_power (pack A eq) eq, pop_pack]

omit [Fintype Z] in
lemma canonical_perm (A : Coeff p U H Z) (z : Z) (w : Word U p) (j : H)
    (σ : Equiv.Perm (Fin p)) :
    canonical A z (w ∘ σ,j) = canonical A z (w,j) := by
  rw [canonical_entry, canonical_entry, symm_invariant]

omit [Fintype Z] in
lemma canonical_of_perm {A : Coeff p U H Z}
    (h : ∀ z w j (σ : Equiv.Perm (Fin p)), A z (w ∘ σ,j) = A z (w,j)) :
    canonical A = A := by
  ext z ⟨w,j⟩
  rw [canonical_entry, symm_fixed (v := fun x => A z (x,j)) (fun y σ => h z y j σ)]

omit [Fintype U] in
lemma append_precomp (x : Word U p) (y : Word U q)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    Fin.append (x ∘ σ) (y ∘ τ) = Fin.append x y ∘ appendPerm σ τ := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [appendPerm_left]
  · simp [appendPerm_right]

omit [Fintype Z] in
lemma pop_invariant (A : Coeff n U H Z) (eq : p+q=n) (x : Word U p) (y : Word U q)
    (z : Z) (j : H) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    pop (canonical A) eq z (x ∘ σ,y ∘ τ,j) = pop (canonical A) eq z (x,y,j) := by
  subst n
  rw [pop_entry, pop_entry, append_precomp, canonical_perm]

omit [Fintype Z] in
lemma canonical_slice (A : Coeff n U H Z) (eq : p+q=n) (v : Word U p → ℝ) :
    canonical (slice (pop (canonical A) eq) v) = slice (pop (canonical A) eq) v := by
  apply canonical_of_perm
  intro z w h σ
  rw [slice_entry, slice_entry]
  exact congrArg (· ⬝ᵥ v) (funext fun x => pop_invariant A eq x w z h (Equiv.refl _) σ)

end LogRank.ScaleModel
