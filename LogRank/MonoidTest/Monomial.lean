module

public import LogRank.MonoidTest.Lower

/-!
# A monomial coefficient detects each usable weight

For a fixed row and support set, average a single coefficient against
one of its summands. Averaging the common group translation kills every
cross term between different active letters. The finite tensor lower
bound then transfers this estimate to the shared scalar tests.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open CharacterMonoid
variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

theorem ip_orth {a b : A} (hne : a ≠ b) (hf : Coeff (P.chi a) f) (hh : Coeff (P.chi b) h) :
    ip f h = 0 := by
  have he := P.component_orth hne f h
  rw [(coeff_iff_component P a f).mp hf,(coeff_iff_component P b h).mp hh] at he
  rw [ip,avg,he,mul_zero]

theorem ip_key_orth {a b : Key P} (ha : a ≠ Key.bad) (hb : b ≠ Key.bad) (hne : a ≠ b)
    (hf : Coeff (charVal a) f) (hh : Coeff (charVal b) h) : ip f h = 0 := by
  apply ip_orth _ hf hh
  intro h
  exact hne ((valid_label ha).symm.trans ((congrArg Key.letter h).trans (valid_label hb)))

theorem shift_pair (f h u v : G → ℂ) :
    avg (fun g => ip (shift g f * u) (shift g h * v)) = ip f h * ip u v := by
  simp only [ip,Pi.mul_apply,shift_apply,map_mul]
  rw [avg_comm,← avg_mul_left]
  refine avg_congr fun t => ?_
  rw [← avg_mul_right]
  refine avg_equiv (Equiv.mulRight t) _ _ fun g => ?_
  exact mul_mul_mul_comm _ _ _ _

omit [Group G] in
theorem ip_sum {B : Type} (s : Finset B) (f : G → ℂ) (F : B → G → ℂ) :
    ip f (∑ i ∈ s, F i) = ∑ i ∈ s, ip f (F i) := by
  simp only [ip,Finset.sum_apply,mul_sum,avg_sum]

omit [Group G] in
theorem ip_smul (f h : G → ℂ) (z : ℂ) : ip f (z • h) = z * ip f h := by
  rw [ip,ip,← avg_mul_left]
  exact avg_congr fun g => by rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem shifted_unit (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) (hu : size f = 1) (g : G) : size (shift g f * y) = 1 := by
  have hh : Coeff x (shift g f) := hf.shift g
  rw [tensor_size hx hy hxy hh hy.coeff,size_shift,hu,one_mul,size,hy.energy_one,Real.sqrt_one]

variable (s : Finset (Key P)) (p : Key P → ℝ)
  (f : Key P → G → ℂ) (w : Key P → Key P)

theorem shifted_ip_sum
    (ha : ∀ a ∈ s, a ≠ Key.bad) (hc : ∀ a ∈ s, Coeff (charVal a) (f a))
    (hn : ∀ a ∈ s, size (f a) = 1) {a : Key P} (has : a ∈ s) :
    avg (fun g => ip (shift g (f a) * charVal (w a))
      (∑ b ∈ s, (p b:ℂ) • (shift g (f b) * charVal (w b)))) = (p a:ℂ) := by
  simp only [ip_sum,ip_smul]
  rw [avg_sum,sum_eq_single_of_mem a has]
  · have he : energy (f a) = 1 := by rw [← size_sq,hn _ has,one_pow]
    rw [avg_mul_left,shift_pair,ip_self,he,(charVal_simple _).unit,Complex.ofReal_one,mul_one,mul_one]
  intro b hb hne
  rw [avg_mul_left,shift_pair,ip_key_orth (ha a has) (ha b hb) (Ne.symm hne)
    (hc a has) (hc b hb),zero_mul,mul_zero]

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq G]

theorem monomial_lower {X : I → Key P} {J : Finset I}
    (hs : (∑ i, X i) ≠ Key.bad)
    (ha : ∀ a ∈ s, a ≠ Key.bad) (hc : ∀ a ∈ s, Coeff (charVal a) (f a))
    (hn : ∀ a ∈ s, size (f a) = 1)
    (hw : ∀ a ∈ s, a + w a = ∑ i, X i)
    (hu : ∀ a ∈ s, ∀ g : G, Supported P (row X) J (shift g (f a) * charVal (w a)))
    {a : Key P} (has : a ∈ s) :
    (1/2:ℝ)^J.card * p a ≤
      (uniform G).E fun g => (uniform (Noise I G)).E fun ω =>
        ‖∑ b ∈ s, (p b:ℂ) * test P (row X) J ω (shift g (f b) * charVal (w b))‖ := by
  let F := fun g : G => ∑ b ∈ s, (p b:ℂ) • (shift g (f b) * charVal (w b))
  have h₁ (g : G) : size (shift g (f a) * charVal (w a)) = 1 := by
    refine shifted_unit (charVal_simple a) (charVal_simple _) ?_ (hc _ has) (hn _ has) g
    rw [← charVal_add (show a + w a ≠ Key.bad by rwa [hw _ has])]
    exact charVal_simple _
  have h₂ : p a ≤ (uniform G).E (fun g => size (F g)) := by
    have he := shifted_ip_sum s p f w ha hc hn has
    calc
      _ ≤ ‖(p a : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
      _ = ‖avg (fun g => ip (shift g (f a) * charVal (w a)) (F g))‖ := congrArg norm he.symm
      _ ≤ _ := by
        refine (norm_avg_le _).trans (E_mono _ fun g _ =>
          (norm_ip_le _ (F g)).trans_eq ?_)
        rw [h₁,one_mul]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  rw [← E_mul_left]
  refine E_mono _ fun g _ => ?_
  have hg : Supported P (row X) J (F g) :=
    supported_sum _ _ fun b hb => (hu b hb g).smul _
  refine (test_abs_ge (row_simple hs) hg).trans_eq ?_
  refine E_congr _ fun ω _ => ?_
  simp only [F,map_sum,map_smul,smul_eq_mul]

end LogRank.MonoidTest
