module
public import LogRank.PPTLinear.Edges
public import LogRank.PPTLinear.Holevo

/-!
# Directional limits along a finite number of program lengths
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Filter Topology Weighted Limit

variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]
  [DecidableEq X] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {μ : Law X} {p : X → Law K} {G : State (X × K)}
  {σ : ℕ → X → State J} {τ : State J} {ρ : X → State I} {T : Mat (I × J)}
  {B C U : ℝ} {m : ℕ} {q : Law (X × X)}

lemma eventual_safe (hG : Good μ p G) (hρ : ∀ x, (ρ x).A.PosDef)
    (ht : τ.A.PosDef) (hσ : ∀ᶠ n in atTop, ∀ x, (σ n x).A.PosDef)
    (h : ∀ x, Converges (fun n => (σ n x).A) τ.A)
    (hs : Independent (mean μ ρ) τ T B) (hc : B^2 < C) (hu : 0 < U) (m : ℕ) :
    ∀ᶠ n in atTop, Safe ρ (σ n) T C U m G := by
  induction m generalizing K with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ m ih =>
    have hc' := (sq_nonneg B).trans_lt hc
    filter_upwards [eventual_left hG hρ ht hσ h hc' hu (hs.2.2.1.trans_lt hc),
      eventual_right hG h hu (hs.2.2.2.trans_lt hc),ih (hG.extend hρ)] with n hl hr ht'
    rw [Safe]
    exact ⟨⟨hl,hr⟩,ht'⟩

omit [DecidableEq X] in
lemma constant_zero (μ : Law X) (τ : State J) :
    holevo μ (fun _ => τ) = 0 := by
  have he : mean μ (fun _ => τ) = τ := by
    apply Limit.state_eq
    simp only [mean,← sum_smul,μ.total,one_smul]
  rw [holevo,he,Law.E_const,sub_self]

lemma baseline (ha : Admits μ ρ m q) (hρ : ∀ x, (ρ x).A.PosDef)
    (ht : τ.A.PosDef) (hs : Independent (mean μ ρ) τ T B) :
    μ.E (fun x => score T (ρ x) τ) = q.E (fun z => score T (ρ z.1) τ) := by
  obtain ⟨p,G,hG,hcontrol⟩ := ha
  have hh := eventual_safe (σ:=fun _ _ => τ) hG hρ ht (Eventually.of_forall fun _ _ => ht)
    (fun _ => .const _) hs (lt_add_one (B^2)) zero_lt_one m
  obtain ⟨_,hedge⟩ := hh.exists
  have hstep := hcontrol (fun _ => τ) (fun _ => ht) T hs.1
    (B^2+1) 1 (by positivity) zero_le_one hedge
  rw [constant_zero,mul_zero,zero_div,sqrt_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hstep
  exact hstep

omit [DecidableEq I] [DecidableEq J] in
lemma score_affine (ρ : State I) (T : Mat (I × J)) {S : State J} {H : Mat J} {t : ℝ}
    (h : S.A = τ.A + t • H) :
    score T ρ S = score T ρ τ + t * linearScore T ρ H := by
  have he : ρ.A ⊗ₖ S.A = ρ.A ⊗ₖ τ.A + t • (ρ.A ⊗ₖ H) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    rw [h]
    simp only [kroneckerMap_apply,Matrix.add_apply,Matrix.smul_apply,mul_smul_comm,mul_add]
  simp only [score,he,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.real_smul,
    Complex.add_re,Complex.re_ofReal_mul,linearScore]

def difference (μ : Law X) (ρ : X → State I) (q : Law (X × X)) (T : Mat (I × J))
    (H : X → Mat J) :=
  |μ.E (fun x => linearScore T (ρ x) (H x)) -
    q.E (fun z => linearScore T (ρ z.1) (H z.2))|

lemma linearize (ha : Admits μ ρ m q) (hρ : ∀ x, (ρ x).A.PosDef)
    (ht : τ.A.PosDef) (hs : Independent (mean μ ρ) τ T B)
    {S : X → State J} {H : X → Mat J} {t : ℝ} (h : ∀ x, (S x).A = τ.A + t • H x)
    (ht' : 0 ≤ t) :
    |μ.E (fun x => score T (ρ x) (S x)) - q.E (fun z => score T (ρ z.1) (S z.2))| =
      t * difference μ ρ q T H := by
  simp only [score_affine _ _ (h _),Law.E_add,Law.E_mul_left,baseline ha hρ ht hs]
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg ht']
  rfl

end LogRank.PPT.Linear
