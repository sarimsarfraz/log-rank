module
public import LogRank.LocalRecord.Accepted
public import LogRank.MarkedRows.Counts

/-!
# Simultaneous prediction on a marked fiber

The number of position sets costs exp(L/80). The exceptionally small
conditional probabilities pay for the lists only at this stage.
-/
@[expose] public section
noncomputable section
namespace LogRank.LocalRecord
open Entropy Entropy.Law Finset Real Heat
open Stretched (prob_or prob_mono_on prob_push prob_union_le absorb_exp)
open scoped Classical
open MonoidRows MonoidTest GroupEntropy CharacterMonoid CharacterMonoid.Key
open MarkedRows (graph record listed GoodBook marks_of_le)
open MarkedPoly (LocalData)
open scoped ComplexConjugate InnerProductSpace Matrix

variable {G A I : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  [Fintype I] [DecidableEq I] {μ : Law (Key P)} {K L : ℝ} {d D : ℕ}
  {u : Key P → G → ℂ} {book : Finset (I × Key P) → Finset (Key P)}
open Stretched (sets mem_sets)
variable {j : I} {x y : Sample I (Key P)}

abbrev Readout (I : Type) (P : Table G A) := Finset I → Key P → Key P → Key P

def extendsAt (μ : Law (Key P)) (K : ℝ) (j : I) (dec : Readout I P)
    (x y : Sample I (Key P)) : Prop :=
  let S := positions μ K j x
  works S (fun a => a ≠ bad) (dec S) j x y

theorem agreement {dec : Readout I P}
    (hx : accept μ K j u D book x) (hy : accept μ K j u D book y)
    (he : code μ K j D x = code μ K j D y)
    (hw : extendsAt μ K j dec x y) (hw' : extendsAt μ K j dec y x)
    (g : G) (ω : Noise I G) :
    (data μ K j x).test (u (x.2 j)) g ω =
    (data μ K j y).test (u (y.2 j)) g ω := by
  obtain ⟨ha,hJ,hxy⟩ := accept_same hx hy he
  let S := positions μ K j x
  let b := rest x.2 j
  let c := rest y.2 j
  have hx' : x.2 j + b = ∑ i, x.1 i := hx.2.2.add
  have hy' : y.2 j + c = ∑ i, y.1 i := hy.2.2.add
  unfold extendsAt works at hw hw'
  dsimp only [remaining] at hw hw'
  rw [← hJ] at hw'
  rw [← add_assoc,hx'] at hw
  rw [← add_assoc,hy',←ha,← joined hxy] at hw'
  have hk : b + outside S y.1 = c + outside S x.1 := hw.2.symm.trans hw'.2
  have hf := hx.2.2.support g
  have hf' := hy.2.2.support g
  simp only [data] at hf hf'
  rw [← hJ,← ha] at hf'
  simp only [data,LocalData.test,← ha,← hJ]
  exact equal_tests hxy hw.1 (by rw [← joined hxy]; exact hw.1) hx'
    (by rw [ha]; exact hy') hk hf hf' ω

omit [DecidableEq I] in
theorem adjusted_cost (h : MarkedRows.Scale d D (Fintype.card I) K L) :
    exp (-2*L) * exp (L/10) + (exp (-2*L))⁻¹ * (2*K^(-(8:ℝ))) ≤ exp (-L) := by
  have ht : K ^ (-(8:ℝ)) ≤ exp (-10*L) :=
    (rpow_le_rpow_of_exponent_le h.hk (by norm_num : -(8:ℝ) ≤ -(1/100:ℝ))).trans h.threshold
  have he : exp (-2*L+L/10) ≤ exp (-(3*L/2)) :=
    exp_le_exp.mpr (by linarith only [h.L1])
  have he' : exp (-(-2*L) + -10*L) ≤ exp (-(3*L/2)) :=
    exp_le_exp.mpr (by linarith only [h.L1])
  rw [← exp_add,← exp_neg]
  refine le_trans (add_le_add he (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht zero_le_two) (exp_pos _).le)) ?_
  rw [mul_left_comm,← exp_add]
  linarith only [he',show 3*exp (-(3*L/2)) ≤ exp (-L) from absorb_exp (by linarith only [h.L1])]

end LogRank.LocalRecord
