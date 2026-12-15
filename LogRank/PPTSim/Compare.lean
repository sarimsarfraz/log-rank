module
public import LogRank.PPTUniversal
public import LogRank.PPTMessage.Main

/-! A coupling distinguishing unequal labels through a squared difference of test scores. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def difference (Q : X → X → ℝ) (z : X × X) :=
  (Q z.1 z.2 - Q z.2 z.2)^2

def discrepancy (ρ : X → State I) (σ : X → State J) (T : Mat (I × J)) :=
  fun i j => score T (ρ i) (σ j)

def Separated (Q : X → X → ℝ) (γ : ℝ) : Prop :=
  ∀ i j, i ≠ j → 4*γ^2 ≤ difference Q (i,j) + difference Q (j,i)

def mismatch (z : X × X) : ℝ := if z.1 = z.2 then 0 else 1

variable {μ : Law X} {p : Law (X × X)} {Q : X → X → ℝ} {γ : ℝ}

lemma symmetric_E (h : Coupling μ p) (f : X × X → ℝ) :
    p.E (fun z => f z.swap) = p.E f := by
  simp only [Law.E,Fintype.sum_prod_type,Prod.swap_prod_mk]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.2.2 j i]

lemma mismatch_le (hc : Coupling μ p) (hγ : 0 < γ) (hs : Separated Q γ)
    (he : p.E (difference Q) ≤ γ^2/8) :
    p.E mismatch ≤ 1/16 := by
  have h : 4*γ^2 * p.E mismatch ≤ p.E (difference Q) + p.E (difference Q) := by
    conv_rhs => rhs; rw [← symmetric_E hc (difference Q)]
    rw [← Law.E_mul_left,← Law.E_add]
    refine p.E_mono fun ⟨i,j⟩ _ => ?_
    by_cases hij : i = j
    · simp [mismatch,difference,hij]
    · simpa only [mismatch,ite_eq_right hij,mul_one,Prod.swap_prod_mk] using hs i j hij
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*γ^2)
  linarith only [h,he]

variable [DecidableEq I] [DecidableEq J] {ρ : X → State I} {σ : X → State J}
    {T : Mat (I × J)}

lemma small_difference (ht : Measurement T)
    (h : ∀ A : Mat ((I × I) × ((J × Bool) × (J × Bool))), Test A →
       |μ.E (fun x => score A (repeatState (ρ x)) (calibrate ht (ρ x) (σ x))) -
        p.E (fun z => score A (repeatState (ρ z.1)) (calibrate ht (ρ z.2) (σ z.2)))| ≤ γ^2/8) :
    p.E (difference (discrepancy ρ σ T)) ≤ γ^2/8 := by
  have he := h _ ht.square
  simp only [square_score,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Law.E_const,zero_sub,abs_neg] at he
  exact (le_abs_self _).trans he

end LogRank.PPT.Sim
