module
public import LogRank.PPTAppend.Square
public import LogRank.PPTMessage.Diagonal

/-!
# Entropy increase under appending a message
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

def sector (K : Type) [DecidableEq K] (x : X) :=
  label K (fun y => if x = y then 1 else 0)

omit [Fintype X] [Fintype K] in
lemma sector_adj (x : X) : (sector K x)ᴴ = sector K x := by
  rw [sector,label,diagonal_conjTranspose]
  congr 1
  funext z
  simp

lemma sector_iso : ∑ x : X, (sector K x)ᴴ * sector K x = 1 := by
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  simp only [sector,label,Matrix.sum_apply,Matrix.one_apply]
  by_cases h : (x,i) = (y,j)
  · simp [h]
  simp [h]

def dephase (G : State (X × K)) : State (X × K) :=
  imageState G (sector K) sector_iso

namespace Good
variable (h : Good μ p G)
include h

lemma sector_diagonal :
    (dephase G).A = diagonal (fun z : X × K => ((μ z.1*p z.1 z.2:ℝ):ℂ)) := by
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  simp only [dephase,imageState,Matrix.sum_apply,sector,label,diagonal_apply,Prod.mk.injEq]
  by_cases he : x = y
  · subst y
    simp [h.block]
  simp [he,Ne.symm he]

lemma sector_channel : Channel G (dephase G) (sector K) := by
  refine ⟨h.pd,?_,sector_iso,rfl⟩
  rw [h.sector_diagonal]
  exact PosDef.diagonal fun z => Complex.pos_iff.mpr
    ⟨mul_pos (h.full _) (h.positive _ _),rfl⟩

lemma sector_entropy : (dephase G).H = μ.H + μ.E (fun x => (p x).H) := by
  rw [(dephase G).entropy_from_diagonal 1 (fun z => μ z.1*p z.1 z.2)
    (by simp) (by simp) (fun z => mul_nonneg (μ.nn _) ((p _).nn _))
    (by simp only [h.sector_diagonal,conjTranspose_one,Matrix.one_mul,Matrix.mul_one])]
  have hl (x : X) (i : K) : log (μ x*p x i) = log (μ x)+log (p x i) :=
    log_mul (h.full _).ne' (h.positive _ _).ne'
  rw [Fintype.sum_prod_type]
  simp only [negMulLog_eq_neg,hl,mul_add,mul_assoc,sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,Law.total,one_mul,Law.H,Law.E,sum_neg_distrib,mul_neg]
  ring

lemma entropy_lower {ρ : X → State I} (hρ : ∀ x, (ρ x).A.PosDef) :
    G.H + μ.E (fun x => (ρ x).H) ≤ (Block.extend G ρ).H := by
  have hy := h.extend hρ
  have hs : Data G (Block.extend G ρ) (dephase G) (dephase (Block.extend G ρ))
      (slot ρ K) (slot ρ K) (sector K) (sector (I × K)) :=
    complete_square (extend_channel h.pd hρ) h.sector_channel hy.sector_channel
      (slot_iso ρ) (fun i x => (label_slot ρ i (fun y => if x = y then 1 else 0)).symm)
  have hg := hs.nonneg
  simp only [gap,h.sector_entropy,hy.sector_entropy,h.next_entropy hρ,Law.E_add] at hg
  linarith only [hg]

end Good
end LogRank.PPT.Block

