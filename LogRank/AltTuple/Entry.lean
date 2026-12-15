module
public import LogRank.AltTuple.Tuple
public import LogRank.AltTuple.Transfer

/-! Translates of tuple-fixed vectors span the identity in every representation. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open GroupEntropy Sections Interaction.Clifford Matrix Subgroup Real
open scoped Matrix ComplexOrder commutatorElement

variable {I : Type} {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

open AltProjective

def Fixes (g : Product α) (S : ∀ i, Finset (α i)) : Prop :=
  ∀ i x, x ∈ S i → (g i : Perm (α i)) x = x

lemma fixes_conj (g h : Product α) (S : ∀ i, Finset (α i))
    (hg : Fixes g (fun i => h i • S i)) : Fixes (h⁻¹*g*h) S := by
  intro i x hx
  have hy := hg i ((h i : Perm (α i)) x) (mem_smul_finset.mpr ⟨x,hx,rfl⟩)
  change (h i : Perm (α i))⁻¹ ((g i : Perm (α i)) ((h i : Perm (α i)) x)) = x
  rw [hy]
  exact (h i : Perm (α i)).symm_apply_apply _

lemma fixes_quotient (g h : Product α) (S : ∀ i, Finset (α i))
    (hg : ∀ i x, x ∈ S i → (g i : Perm (α i)) x = (h i : Perm (α i)) x) :
    Fixes (h⁻¹*g) S := by
  intro i x hx
  change (h i : Perm (α i))⁻¹ ((g i : Perm (α i)) x) = x
  rw [hg i x hx]
  exact (h i : Perm (α i)).symm_apply_apply _

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def onTop {G : Type} [Group G] (U : URep (⊤ : Subgroup G) ι) : URep G ι where
  mat := U.mat.comp Subgroup.topEquiv.symm.toMonoidHom
  inv g := by
    change U.mat (Subgroup.topEquiv.symm g⁻¹) = (U.mat (Subgroup.topEquiv.symm g))ᴴ
    rw [map_inv,U.inv]

variable [Fintype I]

def SmallMatrix (U : URep (Product α) ι) (m : ℕ) : Set (Matrix ι ι ℂ) :=
  {M | ∃ S : ∀ i, Finset (α i),
      (∑ i, ((S i).card:ℝ))*log (m:ℝ) ≤ 40*log (Fintype.card ι:ℝ) ∧
      ∀ g : Product α, Fixes g S → U.mat g * M = M}

theorem identity_span (U : URep (Product α) ι)
    {m : ℕ} (hm : 10^4*(1+log (Fintype.card ι:ℝ))^2 ≤ (m:ℝ))
    (ha : ∀ i, m ≤ 2*Fintype.card (α i)) :
    (1 : Matrix ι ι ℂ) ∈ Submodule.span ℂ (SmallMatrix U m) := by
  let H := (⊤ : Subgroup (Product α))
  let P := unitaryTable H
  rw [← sum_projection_types P U]
  refine Submodule.sum_mem _ fun a ha' => ?_
  let _ : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos a⟩⟩
  have hl : log (Fintype.card (Fin (P.dim a)):ℝ) ≤ log (Fintype.card ι:ℝ) := by
    rw [Fintype.card_fin]
    exact log_le_log (by exact_mod_cast P.pos a) (by exact_mod_cast type_dim_le P U ha')
  have hs : 10^4*(1+log (Fintype.card (Fin (P.dim a)):ℝ))^2 ≤ (m:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (add_le_add_right hl 1) 2)
      (by norm_num)) hm
    exact add_nonneg zero_le_one (log_nonneg (by rw [Fintype.card_fin]; exact_mod_cast P.pos a))
  obtain ⟨S,v,hv,hcost,hfixed⟩ := tuple (onTop (P.rep a)) hs ha
  refine projection_span P U a hv _ fun h M hM => Submodule.subset_span ?_
  refine ⟨fun i => (h.val i) • S i,?_,?_⟩
  · simp only [card_smul_finset]
    exact hcost.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  intro g hg
  exact hM (⟨g,mem_top _⟩ : H) (hfixed _ (fixes_conj g (h : Product α) S hg))

end LogRank.AltTuple
