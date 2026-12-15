module

public import LogRank.MarkedPoly.Model

/-!
# Shift orthogonality and unit tests on a single record

The probes are indexed by original positions. Distinct marked
monomials are already separated by the polynomial variables.
As a function of the common shift, every single-record test stays
within the original irreducible coefficient space.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

lemma uniform_pair {R T : Type} [Fintype R] [Fintype T] [Nonempty R] [Nonempty T]
    (f : R × T → ℝ) :
    (uniform (R × T)).E f = (uniform R).E (fun r => (uniform T).E (fun t => f (r,t))) := by
  apply Complex.ofReal_injective
  simp only [← avg_real]
  exact avg_prod _

lemma ip_pair_swap {R T : Type} [Fintype R] [Fintype T] (f g : R × T → ℂ)
    (ho : ∀ t, ip (fun r => f (r,t)) (fun r => g (r,t)) = 0) : ip f g = 0 := by
  rw [ip,avg_prod,avg_comm]
  exact (avg_congr ho).trans avg_zero

lemma energy_mul_bound {R : Type} [Fintype R] [Nonempty R] (f g : R → ℂ)
    {C : ℝ} (hf : (uniform R).E (fun r => ‖f r‖^4) ≤ C)
    (hg : (uniform R).E (fun r => ‖g r‖^4) ≤ C) : energy (f*g) ≤ C := by
  have he : 2 * energy (f*g) ≤ (uniform R).E (fun r => ‖f r‖^4) +
      (uniform R).E (fun r => ‖g r‖^4) := by
    rw [energy,← E_mul_left,← E_add]
    refine E_mono _ fun r _ => ?_
    rw [Pi.mul_apply,norm_mul,mul_pow]
    nlinarith only [sq_nonneg (‖f r‖^2 - ‖g r‖^2)]
  linarith only [he,hf,hg]

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {I : Type} [Fintype I] [DecidableEq I]
  {μ : Law (Key P)} {K L : ℝ} {d D : ℕ} {u : Key P → G → ℂ}

open MonoidRows

abbrev Probes (I G : Type) := G × Noise I G

lemma right_shift {x f : G → ℂ} (hx : Simple P x) (hf : Coeff x f) (t : G) :
    Coeff x (fun g => f (g*t)) := by
  intro s
  dsimp only
  rw [hf (s*t)]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun g => ?_
  change _ = f (g*t) * x ((g*t)⁻¹*(s*t))
  rw [mul_inv_rev,mul_assoc,hx.comm t⁻¹,← mul_assoc g⁻¹,mul_inv_cancel_right]

lemma pair_coeff {a b : Key P} (hab : a+b ≠ bad) {f k : G → ℂ}
    (hf : Coeff (charVal a) f) (hk : Coeff (charVal b) k) :
    Coeff (charVal (a+b)) (f*k) := by
  rw [charVal_add hab]
  exact hf.mul hk (charVal_simple a) (charVal_simple b)
    (by rw [← charVal_add hab]; exact charVal_simple _)

lemma pair_energy {a b : Key P} (hab : a+b ≠ bad) {f k : G → ℂ}
    (hf : Coeff (charVal a) f) (hk : Coeff (charVal b) k) :
    energy (f*k) = energy f * energy k :=
  tensor_energy (charVal_simple a) (charVal_simple b)
    (by rw [← charVal_add hab]; exact charVal_simple _) hf hk

namespace LocalData

variable (c : LocalData P I) {f : G → ℂ} {a : Key P}

def eval (f : G → ℂ) (z : Probes I G) := c.test f z.1 z.2

lemma coeff (hf : Coeff (charVal a) f) (ω : Noise I G) :
    Coeff (charVal a) (fun g => c.eval f (g,ω)) := by
  let F := probes P (row c.X) c.J ω * part P (row c.X) c.Jᶜ
  have hh : (fun g => c.eval f (g,ω)) = (Fintype.card G:ℂ)⁻¹ •
      ∑ t, (conj (F t) * charVal c.w t) • (fun g => f (g*t)) := by
    funext g
    change ip F (shift g f * charVal c.w) = _
    simp only [ip,avg,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,MonoidTest.shift_apply]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [hh]
  exact (coeff_sum _ _ (fun t _ => (right_shift (charVal_simple a) hf t).smul _)).smul _

lemma test_energy (hv : c.Valid D a f) (hf : Coeff (charVal a) f) (g : G) :
    energy (fun ω => c.test f g ω) = energy f := by
  have ha : a+c.w ≠ bad := by rw [hv.add]; exact hv.total
  unfold test
  rw [test_energy_supported (row_simple hv.total) (hv.support g)]
  rw [pair_energy ha (show Coeff _ (MonoidTest.shift g f) from hf.shift g) (charVal_simple c.w).coeff,
    energy_shift,(charVal_simple _).energy_one,mul_one]

lemma unit (hv : c.Valid D a f) (hf : Coeff (charVal a) f) (hn : size f = 1) :
    energy (c.eval f) = 1 := by
  rw [energy,uniform_pair]
  refine Eq.trans (b := (uniform G).E (fun _ => (1:ℝ))) ?_ (E_const _ _)
  refine E_congr _ fun g _ => ?_
  exact (c.test_energy hv hf g).trans (by rw [← size_sq f,hn,one_pow])

lemma fourth (hv : c.Valid D a f) (hf : Coeff (charVal a) f) (hn : size f = 1) :
    (uniform (Probes I G)).E (fun z => ‖c.eval f z‖^4) ≤ 4^D := by
  rw [uniform_pair]
  refine E_le_of_forall_le _ fun g _ => ?_
  have ht := test_fourth P (row c.X) c.J (shift g f * charVal c.w)
  change _ ≤ (4:ℝ)^c.J.card * energy (fun ω => c.test f g ω) ^ 2 at ht
  rw [c.test_energy hv hf g,← size_sq f,hn,one_pow,one_pow,mul_one] at ht
  exact ht.trans (pow_le_pow_right₀ (by norm_num) hv.degree)

end LocalData

end LogRank.MarkedPoly
