module

public import LogRank.ScaleJoin.Separate

/-!
# Writing two output families as a single dependent product
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {I J : Type} {W : J → Type} {S : I → Type}

def slots (W : J → Type) (S : I → Type) : J ⊕ I → Type := Sum.elim W S

abbrev slotsFinite (W : J → Type) [∀ j, Fintype (W j)]
    (S : I → Type) [∀ i, Fintype (S i)] : (k : J ⊕ I) → Fintype (slots W S k)
  | .inl j => inferInstanceAs (Fintype (W j))
  | .inr i => inferInstanceAs (Fintype (S i))

def split (W : J → Type) (S : I → Type) :
    (∀ k, slots W S k) ≃ ((∀ j, W j) × (∀ i, S i)) := Equiv.sumPiEquivProdPi (slots W S)

def join (w : ∀ j, W j → ℝ) (t : ∀ i, S i → ℝ) : (k : J ⊕ I) → slots W S k → ℝ
  | .inl j => w j
  | .inr i => t i

def high (f : ∀ k, slots W S k → ℂ) (j : J) : W j → ℂ := f (.inl j)

def low (f : ∀ k, slots W S k → ℂ) (i : I) : S i → ℂ := f (.inr i)

variable [Fintype I] [Fintype J]

lemma product_join (w : ∀ j, W j → ℝ) (t : ∀ i, S i → ℝ) :
    product (join w t) = prodVec (product w) (product t) ∘ split W S := by
  funext a
  exact Fintype.prod_sum_type (fun k => join w t k (a k))

lemma product_split (f : ∀ k, slots W S k → ℂ) :
    product f = productPair (product (high f)) (product (low f)) ∘ split W S := by
  funext a
  exact Fintype.prod_sum_type (fun k => f k (a k))

attribute [local instance] slotsFinite

/-- Keep the same decidable equality on the sum index as that used by
`Transfer` on an abstract index type. -/
abbrev classicalSum (J I : Type) : DecidableEq (J ⊕ I) := Classical.typeDecidableEq _

attribute [local instance] classicalSum

variable [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]
  {M : Gauge (∀ i, S i)}

def observe (W : J → Type) [∀ j, Fintype (W j)] (M : Gauge (∀ i, S i)) :=
  pull (split W S) (highId (∀ j, W j) M)

lemma admit_join {w : ∀ j, W j → ℝ} {t : ∀ i, S i → ℝ}
    (hw : ∀ j, vnorm (w j) ≤ 1) (ht : M.adm (product t)) :
    (observe W M).adm (product (join w t)) := by
  rw [product_join]
  exact adm_pull _ (adm_id (product_vnorm hw) ht)

variable {U : Type} [Fintype U] {r : ℝ}

lemma transfer_split {f : ∀ k, slots W S k → ℂ} {t₀ : ∀ i, S i → ℝ}
    (A : Matrix ((∀ j, W j) × (∀ i, S i)) U ℝ) (z : U → ℝ)
    (h₀ : M.adm (product t₀)) (hf : (observe W M).admC (product f))
    (hr : r < overlap (product f) (A.submatrix (split W S) id *ᵥ z)) :
    ∃ (w' : ∀ j, W j → ℂ) (t' : ∀ i, S i → ℂ),
      (∀ j, cnorm (w' j) ≤ 1) ∧ (∀ i, cnorm (t' i) ≤ 1) ∧ M.admC (product t') ∧
      r < overlap (productPair (product w') (product t')) (A *ᵥ z) := by
  rw [product_split] at hf hr
  rw [overlap_rows] at hr
  obtain ⟨w',t',hw',ht',hm',he⟩ := separate h₀ (admC_unpull _ hf)
  exact ⟨w',t',hw',ht',hm',he.symm ▸ hr⟩

end LogRank.ScaleJoin
