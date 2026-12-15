module
public import LogRank.PPTAppend.Rotate
public import LogRank.PPTReflection.Main

/-!
# A commuting pair of appended messages
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset Real
open Reflection
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L M N : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] [DecidableEq K] [DecidableEq L]
    [DecidableEq M] [DecidableEq N]

omit [DecidableEq N] in
lemma complete_square {G : State K} {W : State L} {V : State M} {R : State N}
    {D : I → Matrix L K ℂ} {E : I → Matrix N M ℂ}
    {Z : J → Matrix M K ℂ} {Y : J → Matrix N L ℂ}
    (d : Channel G W D) (z : Channel G V Z) (y : Channel W R Y)
    (e : ∑ i, (E i)ᴴ * E i = 1) (comm : ∀ i b, E i * Z b = Y b * D i) :
    Data G W V R D E Z Y := by
  refine ⟨d,⟨z.new,y.new,e,?_⟩,z,y,comm⟩
  rw [← z.push]
  have h (i : I) (b : J) : E i * (Z b * G.A * (Z b)ᴴ) * (E i)ᴴ =
      chain D Y (i,b) * G.A * (chain D Y (i,b))ᴴ := by
    simp only [chain,← comm,conjTranspose_mul,Matrix.mul_assoc]
  simp only [Matrix.mul_sum,Matrix.sum_mul,h]
  simpa only [Fintype.sum_prod_type] using (d.comp y).push

variable [DecidableEq X] [DecidableEq I] [DecidableEq J]

def swapSlots (X I J K : Type) : X × J × I × K ≃ X × I × J × K :=
  ⟨fun z => (z.1,z.2.2.1,z.2.1,z.2.2.2),fun z => (z.1,z.2.2.1,z.2.1,z.2.2.2),
    fun _ => rfl,fun _ => rfl⟩

def past (ρ : X → State I) (J K : Type) [DecidableEq J] [DecidableEq K] (i : I) :=
  (slot ρ (J × K) i).submatrix (swapSlots X I J K) id

lemma past_iso (ρ : X → State I) :
    ∑ i, (past ρ J K i)ᴴ * past ρ J K i = 1 := by
  have he (i : I) : (past ρ J K i)ᴴ * past ρ J K i =
      (slot ρ (J × K) i)ᴴ * slot ρ (J × K) i := by
    ext a b : 1
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Fintype.sum_equiv (swapSlots X I J K) _ _ fun _ => rfl
  simp_rw [he,slot_iso]

lemma slot_commute (ρ : X → State I) (σ : X → State J) (i : I) (b : J) :
    past ρ J K i * slot σ K b = slot σ (I × K) b * slot ρ K i := by
  ext ⟨x,j,a,k⟩ z : 1
  have h : (past ρ J K i * slot σ K b) (x,j,a,k) z =
      (slot ρ (J × K) i * slot σ K b) (x,a,j,k) z := rfl
  rw [h,slot_mul,slot_mul]
  simp only [slot,of_apply]
  split <;> ring

lemma message_square {G : State (X × K)} (hG : G.A.PosDef)
    {ρ : X → State I} {σ : X → State J}
    (hρ : ∀ x, (ρ x).A.PosDef) (hσ : ∀ x, (σ x).A.PosDef) :
    Data G (extend G ρ) (extend G σ) (extend (extend G ρ) σ)
      (slot ρ K) (past ρ J K) (slot σ K) (slot σ (I × K)) :=
  complete_square (extend_channel hG hρ) (extend_channel hG hσ)
    (extend_channel (extend_pos hG hρ) hσ) (past_iso ρ) (slot_commute ρ σ)

end LogRank.PPT.Block

