module
public import LogRank.InverseProduct.Join
public import LogRank.InverseProduct.Spec

/-! Expansion at idempotents via triangular sums on a finite partial order. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


section Triangular

variable {I : Type} [Fintype I] [PartialOrder I]

def below (d : I) := univ.filter (· ≤ d)

@[simp] lemma mem_below {a b : I} : a ∈ below b ↔ a ≤ b := by simp [below]

lemma triangular_unique (f g : I → ℝ) (a : I)
    (h : ∀ d ≤ a, ∑ b ∈ below d, f b = ∑ b ∈ below d, g b) : f a = g a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have he := h a le_rfl
    have hm : a ∈ below a := mem_below.mpr le_rfl
    rw [← add_sum_erase _ _ hm,← add_sum_erase _ g hm] at he
    have hd : ∑ b ∈ (below a).erase a, f b = ∑ b ∈ (below a).erase a, g b := by
      apply sum_congr rfl
      intro b hb
      obtain ⟨hne,hba⟩ := mem_erase.mp hb
      have hl := mem_below.mp hba
      exact ih b (lt_of_le_of_ne hl hne) (fun d hd => h d (hd.trans hl))
    rw [hd] at he
    exact add_right_cancel he

def cumulative (I : Type) [Fintype I] [PartialOrder I] : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
  LinearEquiv.ofInjectiveEndo {
    toFun f d := ∑ b ∈ below d, f b
    map_add' f g := by ext; simp [sum_add_distrib]
    map_smul' c f := by ext; simp [mul_sum]
  } (by
    intro f g h
    exact funext fun a => triangular_unique f g a (fun d _ => congrFun h d))

end Triangular

variable {S : Type} [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]

def block (f : S → Bool) (a : Idem S) : Matrix S S ℝ :=
  Matrix.of fun x y => (cumulative (Idem S)).symm (fun d => sign (f (x*d.val*y))) a

lemma block_sum (f : S → Bool) (d : Idem S) (x y : S) :
    ∑ b ∈ below d, block f b x y = sign (f (x*d.val*y)) :=
  congrFun ((cumulative (Idem S)).apply_symm_apply (fun e => sign (f (x*e.val*y)))) d

lemma block_restrict (f : S → Bool) (a b : Idem S) (x y : S) :
    block f a (x*b.val) y = if a ≤ b then block f a x y else 0 := by
  apply triangular_unique (fun t => block f t (x*b.val) y)
    (fun t => if t ≤ b then block f t x y else 0) a
  intro d _
  rw [block_sum,← sum_filter]
  have he : (below d).filter (· ≤ b) = below (b ⊓ d) := by
    ext c
    simp [and_comm]
  rw [he,block_sum,inf_val,mul_assoc x b.val d.val]

end LogRank.InverseProduct

