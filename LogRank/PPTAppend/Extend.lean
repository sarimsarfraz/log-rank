module
public import LogRank.PPTAppend.Slot

/-!
# Strict positivity and the new diagonal label blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset Real
open Reflection
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I K : Type} [Fintype X] [Fintype I] [Fintype K]
    [DecidableEq X] [DecidableEq I] [DecidableEq K]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}

def extend (G : State (X × K)) (ρ : X → State I) : State (X × I × K) :=
  imageState G (slot ρ K) (slot_iso ρ)

def nextLaw (p : X → Law K) (ρ : X → State I) (x : X) : Law (I × K) where
  mass z := (ρ x).eig z.1 * p x z.2
  nn _ := mul_nonneg ((ρ x).eig_nonneg _) ((p x).nn _)
  total := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,Law.total,mul_one,State.eig_sum]

lemma slot_entry (A : Mat (X × K)) (ρ : X → State I) (x y : X) (i j : I) (k l : K) :
    (∑ a, slot ρ K a * A * (slot ρ K a)ᴴ) (x,i,k) (y,j,l) =
      A (x,k) (y,l) * ((ρ y).factorᴴ * (ρ x).factor) j i := by
  rw [Matrix.sum_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_slot_adj,slot_mul,conjTranspose_apply,Complex.star_def]
  ring

lemma slot_identity (ρ : X → State I) :
    (∑ a, slot ρ K a * (slot ρ K a)ᴴ) =
      diagonal (fun z : X × I × K => ((ρ z.1).eig z.2.1:ℂ)) := by
  ext ⟨x,i,k⟩ ⟨y,j,l⟩ : 1
  have h := slot_entry (1 : Mat (X × K)) ρ x y i j k l
  simp only [Matrix.mul_one,Matrix.one_apply,Prod.mk.injEq] at h
  rw [h,diagonal_apply]
  by_cases he : x = y
  · subst y
    rw [State.factor_left,diagonal_apply]
    simp only [Prod.mk.injEq,true_and]
    by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi,hk,eq_comm]
  simp [he]

lemma extend_pos (hG : G.A.PosDef) {ρ : X → State I} (hρ : ∀ x, (ρ x).A.PosDef) :
    (extend G ρ).A.PosDef := by
  refine image_pos hG (slot ρ K) ?_
  rw [slot_identity]
  exact PosDef.diagonal fun z => Complex.pos_iff.mpr ⟨(ρ z.1).eig_pos (hρ _) _,rfl⟩

lemma extend_channel (hG : G.A.PosDef) {ρ : X → State I} (hρ : ∀ x, (ρ x).A.PosDef) :
    Channel G (extend G ρ) (slot ρ K) := ⟨hG,extend_pos hG hρ,slot_iso ρ,rfl⟩

lemma Good.extend (h : Good μ p G) {ρ : X → State I} (hρ : ∀ x, (ρ x).A.PosDef) :
    Good μ (nextLaw p ρ) (Block.extend G ρ) := by
  refine ⟨h.full,fun x i => mul_pos ((ρ x).eig_pos (hρ x) i.1) (h.positive x i.2),
    extend_pos h.pd hρ,?_⟩
  rintro x ⟨i,k⟩ ⟨j,l⟩
  simp only [Block.extend,imageState,slot_entry,h.block,State.factor_left,diagonal_apply,
    Prod.mk.injEq,nextLaw,Complex.ofReal_mul]
  by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi,hk,eq_comm]
  ring

omit [DecidableEq X] in
lemma Good.next_entropy (h : Good μ p G) {ρ : X → State I} (hρ : ∀ x, (ρ x).A.PosDef)
    (x : X) : (nextLaw p ρ x).H = (ρ x).H + (p x).H := by
  have he (i : I) (k : K) : log ((ρ x).eig i * p x k) =
      log ((ρ x).eig i) + log (p x k) :=
    log_mul ((ρ x).eig_pos (hρ _) _).ne' (h.positive x k).ne'
  rw [Law.H,Law.E,Fintype.sum_prod_type,State.H_eq]
  simp only [nextLaw,he,mul_add,mul_assoc,sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,Law.total,one_mul,State.eig_sum]
  simp only [Law.H,Law.E,State.spectrum]
  ring

end LogRank.PPT.Block

