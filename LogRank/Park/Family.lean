module
public import LogRank.Park.Smooth

/-! Average entropy, interaction and sparsity of families of finite laws. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The index is sampled once for a component. Mean entropy is the
entropy conditional on that index. -/
structure Family (G : Type) [Fintype G] where
  I : Type
  [finite : Fintype I]
  μ : Law I
  P : I → Law G

attribute [instance] Family.finite

namespace Family

variable (F : Family G)

def h := F.μ.E fun i => (F.P i).H

def e := F.μ.E fun i => F.μ.E fun j => inter (F.P i) (F.P j)

def Sparse (r : ℝ) : Prop := ∀ V : AddSubgroup G,
    F.μ.E (fun i => hidden (F.P i) V) ≤ r * size V

def quotient (V : AddSubgroup G) : Family (G ⧸ V) where
  I := F.I
  μ := F.μ
  P i := proj V (F.P i)

def sums : Family G where
  I := F.I × F.I
  μ := F.μ.pair F.μ
  P x := F.P x.1 ⊛ F.P x.2

omit [AddCommGroup G] in
lemma h_nn : 0 ≤ F.h := F.μ.E_nonneg fun _ => H_nonneg _

lemma e_nn : 0 ≤ F.e :=
  F.μ.E_nonneg fun _ => F.μ.E_nonneg fun _ => inter_nn _ _

lemma e_le : F.e ≤ F.h :=
  F.μ.E_mono fun _ _ => F.μ.E_le_of_forall_le fun _ _ => inter_le _ _

lemma h_sums : F.sums.h = 2 * F.h - F.e := by
  change (F.μ.pair F.μ).E (fun x => (F.P x.1 ⊛ F.P x.2).H) = _
  rw [E_pair]
  simp only [e,h,inter,E_sub,E_add,E_const]
  ring

lemma sums_quotient (V : AddSubgroup G) :
    (F.quotient V).sums.h = (F.sums.quotient V).h := by
  simp only [sums,quotient,h,proj_conv]
  rfl

lemma diff (V : AddSubgroup G) :
    F.h - (F.quotient V).h = F.μ.E (fun i => hidden (F.P i) V) := by
  simp only [h,quotient,hidden,E_sub]
  rfl

lemma sparse_iff (r : ℝ) :
    F.Sparse r ↔ ∀ V : AddSubgroup G, F.h - (F.quotient V).h ≤ r * size V := by
  simp only [Sparse,diff]

lemma h_quotient_le (V : AddSubgroup G) : (F.quotient V).h ≤ F.h :=
  F.μ.E_mono fun i _ => proj_H_le (F.P i) V

lemma h_nested (U : AddSubgroup G) (W : AddSubgroup (G ⧸ U)) :
    ((F.quotient U).quotient W).h = (F.quotient (pre U W)).h := by
  simp only [quotient,h,proj_proj]
  rfl

@[simp] lemma h_bot : (F.quotient ⊥).h = F.h := by
  simp only [h,quotient,proj_bot]
  rfl

end Family

end LogRank.Park
